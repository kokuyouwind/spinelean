# frozen_string_literal: true

require_relative "source_rewrite_hidden_class"

module SourceRewrite
  # `a[i], b.x = e1, e2`・`(a, b), c = e`・`A, B = 1, 2` のように、左辺に変数でないものがある多重代入と、値を使う多重代入。
  #
  # CRuby と同じく、左辺の受け手と添字を左から順に読み、右辺を読んで、左から順に代入する。`*r` があり、左辺が変数だけの形は StatementPass が書き換える。
  class MultiPass < Pass
    VARIABLES = [Prism::LocalVariableTargetNode, Prism::InstanceVariableTargetNode, Prism::GlobalVariableTargetNode, Prism::ClassVariableTargetNode].freeze
    # 局所変数を変えない式を作るノード
    CALM = [Prism::CallNode, Prism::ArgumentsNode, Prism::ArrayNode, Prism::ParenthesesNode, Prism::StatementsNode, Prism::LocalVariableReadNode,
            Prism::InstanceVariableReadNode, Prism::GlobalVariableReadNode, Prism::ConstantReadNode, Prism::IntegerNode, Prism::FloatNode,
            Prism::StringNode, Prism::SymbolNode, Prism::NilNode, Prism::TrueNode, Prism::FalseNode, Prism::SelfNode].freeze

    private

    def plan
      return if helpers_redefined?

      own_to_ary = @src.include?("to_ary") || @nodes.grep(Prism::DefNode).any? { |n| %i[method_missing respond_to_missing? respond_to?].include?(n.name) }
      @nodes.grep(Prism::MultiWriteNode).each do |n|
        ts = targets(n)
        next unless ts.all? { |t| target?(t) } && !heredocs_in?(n)
        next if ts.all? { |t| t.is_a?(Prism::LocalVariableTargetNode) || (t.is_a?(Prism::InstanceVariableTargetNode) && !in_body?(n) && !class_function?(n)) } && n.rest.nil? && (!used?(n) || pairs?(n))
        # 値の to_ary を呼ぶのは、値を分けるところだけ
        next if own_to_ary && !(bare?(n) && ts.none?(Prism::MultiTargetNode))

        consts = ts.any? { |t| t.is_a?(Prism::ConstantTargetNode) }
        next if consts && (used?(n) || !statement?(n) || @src.byteslice(n.location.start_offset, n.location.length).include?("\n"))

        @edits[n] = -> { consts || plain_statement?(n) ? multi_text(n) : "(#{multi_text(n)})" }
      end
    end

    def bare?(n) = n.value.is_a?(Prism::ArrayNode) && n.value.opening_loc.nil?

    def targets(n) = [*n.lefts, *(n.rest.expression if n.rest.is_a?(Prism::SplatNode)), *n.rights]

    def target?(t)
      case t
      when *VARIABLES, Prism::ConstantTargetNode then true
      when Prism::IndexTargetNode then t.block.nil? && (t.arguments&.arguments || []).none? { |a| a.is_a?(Prism::SplatNode) || a.is_a?(Prism::KeywordHashNode) }
      when Prism::CallTargetNode then !t.safe_navigation?
      when Prism::MultiTargetNode then targets(t).all? { |x| target?(x) && !x.is_a?(Prism::ConstantTargetNode) }
      else false
      end
    end

    def statement?(n) = @parent[n].is_a?(Prism::StatementsNode) && [Prism::ProgramNode, Prism::ClassNode, Prism::ModuleNode].any? { |k| @parent[@parent[n]].is_a?(k) }

    # クラスの本体の文か（harness/ast.rb は、クラス自身のインスタンス変数への多重代入を読まない）
    def in_body?(n) = @parent[n].is_a?(Prism::StatementsNode) && [Prism::ClassNode, Prism::ModuleNode].any? { |k| @parent[@parent[n]].is_a?(k) }

    # クラスの関数の中か（上と同じ）
    def class_function?(n) = (d = enclosing(n, Prism::DefNode)) ? !d.receiver.nil? || enclosing(d, Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode).is_a?(Prism::SingletonClassNode) : false

    # 括弧なしで文を並べて書けるところにある、値を使わない文か（`… if c` のように後ろに続くものがない）
    def plain_statement?(n)
      return false if used?(n) || @src.byteslice(n.location.start_offset, n.location.length).include?("\n")

      up = @parent[@parent[n]]
      [Prism::ProgramNode, Prism::DefNode, Prism::BlockNode, Prism::BeginNode, Prism::ElseNode].any? { |k| up.is_a?(k) } || (up.respond_to?(:end_keyword_loc) && !up.end_keyword_loc.nil?)
    end

    # 多重代入の値が使われうるか
    def used?(n)
      up = @parent[n]
      !(up.is_a?(Prism::StatementsNode) && (!up.body.last.equal?(n) || @parent[up].is_a?(Prism::ProgramNode)))
    end

    # harness/ast.rb が、値を使う形のまま読むもの
    def pairs?(n) = bare?(n) && n.value.elements.none?(Prism::SplatNode) && n.value.elements.size == n.lefts.size && n.lefts.size > 1 && n.lefts.map(&:name).uniq.size == n.lefts.size

    def multi_text(n)
      setup = []
      v = temp
      keep = calm_names(n)
      steps = assign_parts(n, v, bare?(n) || n.value.is_a?(Prism::ArrayNode), setup, keep)
      value = bare?(n) ? (n.value.elements.any?(Prism::SplatNode) ? text(n.value) : "[#{text(n.value)}]") : "(#{text(n.value)})"
      [*first_reads(n), *setup, "#{v} = #{value}", *steps, *(v if used?(n))].join("; ")
    end

    # 左辺の変数をこの多重代入の中で読むなら、初めて出てきた変数でも nil と読めるようにしておく
    def first_reads(n)
      written = descendants(n).grep(Prism::LocalVariableTargetNode).map(&:name)
      (descendants(n).grep(Prism::LocalVariableReadNode).map(&:name) & written).map { |name| "#{name} = #{name}" }
    end

    # 左辺を読んだ後、代入するまでに変わらない局所変数か
    def calm_names(n)
      written = descendants(n).grep(Prism::LocalVariableTargetNode).map(&:name)
      return ->(_) { false } unless descendants(n.value).all? { |x| CALM.any? { |k| x.is_a?(k) } }

      closures = @nodes.select { |x| x.class.name.match?(/LocalVariable(?!Read)/) && x.respond_to?(:depth) && x.depth.positive? }.map(&:name)
      ->(name) { !written.include?(name) && !closures.include?(name) }
    end

    # 値の変数 v を分けて代入する文。array は、v が必ず配列か
    def assign_parts(n, v, array, setup, keep)
      out = []
      t = array ? v : temp
      out << "#{t} = #{v}.is_a?(Array) ? #{v} + [] : [#{v}]" unless array
      l, m = n.lefts.size, n.rights.size
      puts = targets(n).to_h { |x| [x, writer(x, setup, keep)] }.compare_by_identity
      rest = n.rest.is_a?(Prism::SplatNode) ? n.rest.expression : nil
      from = temp if m.positive?
      out << "#{from} = #{t}.size - #{m} > #{l} ? #{t}.size - #{m} : #{l}" if from
      n.lefts.each_with_index { |x, i| out.concat(puts[x].("#{t}[#{i}]")) }
      out.concat(puts[rest].("#{t}.drop(#{l})#{".take(#{from} - #{l})" if from}")) if rest
      n.rights.each_with_index { |x, i| out.concat(puts[x].("#{t}[#{from} + #{i}]")) }
      out
    end

    # 左辺 t の受け手と添字を読む文を setup に足し、値の文面をもらって代入する文を返す手続きを作る
    def writer(t, setup, keep)
      hold = lambda do |x|
        next text(x) if (constant?(x) && !x.is_a?(Prism::SelfNode)) || (x.is_a?(Prism::LocalVariableReadNode) && keep.(x.name))

        name = temp
        setup << "#{name} = (#{text(x)})"
        name
      end
      case t
      when Prism::IndexTargetNode
        r = hold.(t.receiver)
        is = (t.arguments&.arguments || []).map(&hold)
        ->(v) { ["#{r}[#{is.join(", ")}] = #{v}"] }
      when Prism::CallTargetNode
        # `self.x` は private でも呼べ、`self[i]` は呼べない
        r = t.receiver.is_a?(Prism::SelfNode) ? "self" : hold.(t.receiver)
        ->(v) { ["#{r}.#{t.name.to_s.delete_suffix("=")} = #{v}"] }
      when Prism::MultiTargetNode
        inner = temp
        parts = assign_parts(t, inner, false, setup, keep)
        ->(v) { ["#{inner} = #{v}", *parts] }
      else ->(v) { ["#{text(t)} = #{v}"] }
      end
    end
  end

  # 意味論に形がない組み込みのメソッドの呼び出しを、最初の文の前に置いた `def __sr_…` の呼び出しにする（docs/decisions/2026-12-24-helper-methods.md）。
  # ブロックはそのまま渡すので、中の break・next・return は書いたとおりに動く。
  class HelperPass < Pass
    include Prelude

    # 名前 => [引数, 本体, 本体が呼ぶ組み込みのメソッド, 一緒に置く定義]
    DEFS = {
      fetch: ["r, k", <<~RUBY, %i[size [] key? fetch]],
        if r.is_a?(Array); k.is_a?(Integer) ? (k < r.size && k >= -r.size ? r[k] : (r[k]; yield(k))) : __sr_out_of_model("Array#fetch with a block and an index that is not an Integer")
        elsif r.is_a?(Hash); r.key?(k) ? r[k] : yield(k)
        else r.fetch(k)
        end
      RUBY
      # 既定値とブロックの両方を渡すと、既定値は評価するだけ
      fetch_also: ["r, k, d", "__sr_fetch(r, k) { |x| yield(x) }", %i[], %i[fetch]],
      then: ["x", "yield(x)", %i[]],
      tap: ["x", "yield(x); x", %i[]],
      # `Range#%` は step の別の名前。ほかのクラスの % は、ブロックを使わない
      mod: ["r, n", "r.is_a?(Range) ? r.step(n) { |x| yield(x) } : r % n", %i[% step]],
      reinitialize: ["a, n", "a.is_a?(Array) && n.is_a?(Integer) ? a.replace(Array.new(n) { |i| yield(i) }) : __sr_out_of_model(\"initialize with a block of another value\")", %i[replace initialize]],
      # ブロックの間は受け手の `each_key` の途中と同じ（新しいキーを足せない）。戻ったら、キーが残っているときだけ値を入れる。
      # `merge_text` が、ファイルに合わせて行を足す
      merge_all: ["h, os", <<~RUBY, %i[each each_key key? [] []= merge]],
        os.each { |o|
        (o.is_a?(Hash) ? o : {}.merge(o)).each { |k, v|
        if h.key?(k)
        k = h.keys.find { |x| x.eql?(k) } || k
        a = h[k]
        r = nil
        h.each_key { r = yield(k, a, v); break }
        h[k] = r if h.key?(k)
        else h[k] = v
        end } }
        h
      RUBY
      update: ["h, os", "h.update({}); __sr_merge_all(h, os) { |k, a, b| yield(k, a, b) }", %i[update], %i[merge_all]],
      merge!: ["h, os", "h.merge!({}); __sr_merge_all(h, os) { |k, a, b| yield(k, a, b) }", %i[merge!], %i[merge_all]],
      merge: ["h, os", "__sr_merge_all(h.merge({}), os) { |k, a, b| yield(k, a, b) }", %i[merge], %i[merge_all]],
      product: ["r, ps", "ps.each { |x| yield(x) }; r", %i[each]],
      hash_of: ["x", <<~'RUBY', %i[merge each_with_index size [] []= raise class inspect]],
        if x.is_a?(Hash); {}.merge(x)
        elsif x.is_a?(Array); h = {}
        x.each_with_index { |e, i| e.is_a?(Array) || raise(ArgumentError, "wrong element type #{e.nil? ? "nil" : e.class} at #{i} (expected array)"); e.size == 1 || e.size == 2 || raise(ArgumentError, "invalid number of elements (#{e.size} for 1..2)"); h[e[0]] = e[1] }
        h
        else __sr_out_of_model("Hash[] of a value other than a Hash or an Array")
        end
      RUBY
      isqrt: ["n", <<~'RUBY', %i[< + / >]],
        n.is_a?(Integer) || __sr_out_of_model("Integer.sqrt of a value other than an Integer")
        raise(Math::DomainError, "Numerical argument is out of domain - \"isqrt\"") if n < 0
        x = n
        y = (n + 1) / 2
        while y < x; x = y; y = (x + n / x) / 2; end
        x
      RUBY
    }.freeze

    SAFE = %i[fetch merge merge! update % then yield_self tap].freeze
    # `send(:initialize, n) { … }` のブロックに書ける、例外を起こさず、ほかの値も変えない呼び出し
    SIMPLE = %i[+ - * to_s to_f even? odd? zero? succ pred].freeze

    private

    def plan
      return if helpers_redefined? || @src.include?("BasicObject") || @root.statements.body.empty?

      @named = method_names
      @used = []
      @held = {}.compare_by_identity
      @nodes.grep(Prism::CallNode).each { |n| call(n) unless (n.safe_navigation? && !(SAFE.include?(n.name) && n.block.is_a?(Prism::BlockNode))) || heredocs_in?(n) }
      return if @used.empty?

      prepend_definitions { @used.flat_map { |k| [*DEFS[k][3], k] }.uniq.map { |k| definition(k) }.join }
    end

    # Array・Hash・Struct の中身を書き換えうる呼び出し
    CONTENTS = /<<|\.\w+\s*(?:[-+*\/|&%]|\*\*|\|\||&&|<<|>>)?=(?![=~>])|\]\s*(?:[-+*\/|&]|\|\||&&)?=(?![=~])|\.(?:push|append|concat|insert|unshift|prepend|pop|shift|clear|replace|store|fill|delete\w*|update|keep_if|\w+!)|\b(?:send|__send__|public_send|method)\b/n

    # `merge_all` の本体。中身を書き換えうるファイルでは、ブロックがキーの中身を（入れ子の中まで）変えたら対象外で止める
    # （CRuby と Spinel は、覚えたハッシュ値で同じ組に入れる）。変わったかは、前に作った表からキーを引けるかで見る。`freeze` のあるファイルでは、ブロックが凍結した受け手に書かない:
    # CRuby は値が変わらなければ例外にせず、Spinel はいつも FrozenError
    def merge_text(body)
      if code.match?(CONTENTS)
        body = body.sub("r = nil", "s = { k => nil }\nr = nil")
                   .sub("h[k] = r if", "s.key?(k) || #{PREFIX}out_of_model(\"merge whose block changes the contents of a key\")\nh[k] = r if")
      end
      return body unless code.match?(/\bfreeze\b/n)

      body.sub("h[k] = r if", "h.frozen? && (r.equal?(a) ? #{PREFIX}out_of_model(\"merge whose block freezes the Hash and returns the old value\") : h.update({}))\nh[k] = r if")
    end

    def definition(k)
      params, code = DEFS[k]
      code = merge_text(code) if k == :merge_all
      "def #{PREFIX}#{k}(#{params}); #{code.lines.map(&:strip).join("; ")}; end;"
    end

    # k の定義を使ってよいか。受け手がこのファイルのクラスの値かもしれなければ使わない
    def usable?(k, name)
      return !merge_named?(name) && !merge_blocked?(k) if MERGES.include?(k)
      return false if @named.include?(name)

      [k, *DEFS[k][3]].none? { |d| (DEFS[d][2] & core_defs).any? }
    end

    # 組み込みのクラスに書いた（かもしれない）def の名前
    def core_defs
      @core_defs ||= @nodes.grep(Prism::DefNode).select { |d|
        next false if d.receiver.is_a?(Prism::SelfNode)

        c = owner_class(d)
        c.nil? || CORE_NAMES.include?(c.name) || (c.superclass.respond_to?(:name) && CORE_NAMES.include?(c.superclass.name))
      }.map(&:name)
    end

    def use(n, k, name = n.name, &blk)
      return unless usable?(k, name)

      @used |= [k]
      @edits[n] = n.safe_navigation? ? -> { (t = @held[n] = temp) && "((#{t} = (#{text(n.receiver)})).nil? ? nil : #{instance_exec(&blk)})" } : blk
    end

    # 受け手の文面。`x&.m` では、nil か調べた変数
    def held(n) = @held[n] || text(n.receiver)

    def call(n)
      as = n.arguments&.arguments || []
      kh = as.last if as.last.is_a?(Prism::KeywordHashNode)
      block = n.block.is_a?(Prism::BlockNode)
      return kernel_call(n, as) if n.receiver.nil?
      return output_call(n, as) if stream?(n.receiver)
      return constant_call(n, as, kh) if n.receiver.is_a?(Prism::ConstantReadNode) && CORE_NAMES.include?(n.receiver.name)
      return if n.receiver.slice == "ENV"
      return if kh && !(MERGES.include?(n.name) && (block && as.size == 1 || n.block.is_a?(Prism::BlockArgumentNode) && n.block.expression))
      splat = as.any?(Prism::SplatNode)
      return use(n, :then) { "#{PREFIX}then(#{text(n.receiver)}) #{text(n.block)}" } if %i[class_eval module_eval].include?(n.name) && as.empty? && block && selfless?(n)
      return if as.any? { |a| a.is_a?(Prism::BlockArgumentNode) || a.is_a?(Prism::ForwardingArgumentsNode) } || (splat && !(block && (MERGES.include?(n.name) || n.name == :product)) && !(MERGES.include?(n.name) && n.block.is_a?(Prism::BlockArgumentNode)))

      case n.name
      when :fetch
        return if !block || hashed?

        use(n, :fetch) { "#{PREFIX}fetch(#{held(n)}, #{text(as[0])}) #{text(n.block)}" } if as.size == 1
        use(n, :fetch_also, :fetch) { "#{PREFIX}fetch_also(#{held(n)}, #{text(as[0])}, #{text(as[1])}) #{text(n.block)}" } if as.size == 2
      when :then, :yield_self, :tap
        k = n.name == :tap ? :tap : :then
        use(n, k) { "#{PREFIX}#{k}(#{held(n)}) #{text(n.block)}" } if block && as.empty?
      when :% then use(n, :mod) { "#{PREFIX}mod(#{held(n)}, #{text(as[0])}) #{text(n.block)}" } if block && as.size == 1
      when :send, :__send__
        use(n, :reinitialize) { "#{PREFIX}reinitialize(#{text(n.receiver)}, #{text(as[1])}) #{text(n.block)}" } if block && as.size == 2 && as[0].is_a?(Prism::SymbolNode) && as[0].unescaped == "initialize" && simple_block?(n.block)
      when :merge, :merge!, :update
        use(n, n.name) { "#{PREFIX}#{n.name}(#{held(n)}, [#{kh ? hash_text(kh.elements) : as.map { |a| text(a) }.join(", ")}]) #{text(n.block)}" } if block && !as.empty? && !hashed? && merge_block?(n)
        merge_own(n, as, kh) if block && !as.empty? && !hashed? && !n.safe_navigation? && merge_named?(n.name) && merge_block?(n)
        merge_passed(n, as, kh) if n.block.is_a?(Prism::BlockArgumentNode) && n.block.expression && !n.safe_navigation? && !hashed?
      when :product
        use(n, :product) { (t = temp) && "(#{t} = (#{text(n.receiver)}); #{PREFIX}product(#{t}, #{t}.product(#{as.map { |a| text(a) }.join(", ")})) #{text(n.block)})" } if block
      when :each_pair
        # Hash の each_pair は each の別の名前。Enumerator の inspect だけが違うので、すぐ次のメソッドを呼ぶ形だけ
        up = @parent[n]
        chained = up.is_a?(Prism::CallNode) && n.equal?(up.receiver) && %i[to_a map with_index next each_with_index select each_with_object with_object to_h first].include?(up.name)
        @edits[n] = -> { "#{text(n.receiver)}.each" } if chained && as.empty? && n.block.nil? && !@named.include?(:each_pair) && !code.match?(/\b(?:Struct|OpenStruct|Data)\b/n)
      end
    end

    # `h.merge(o, &b)`: b が Proc なら、b を呼ぶブロックを書く。中身はわからないので、ブロックの条件をファイルの全体で見る
    def merge_passed(n, as, kh)
      b = n.block.expression
      return if code.match?(/\bFiber\b/n) || key_changed?(n, @nodes)
      return merge_any(n, as, kh) if kh || as.empty? || merge_named?(n.name) || !(b.is_a?(Prism::LocalVariableReadNode) && simple_operand?(n.receiver) && as.all? { simple_operand?(_1) && !_1.is_a?(Prism::SplatNode) })

      use(n, n.name) do
        xs = as.map { text(_1) }.join(", ")
        "(#{b.name}.nil? ? #{text(n.receiver)}.#{n.name}(#{xs}) : #{b.name}.is_a?(Proc) ? #{PREFIX}#{n.name}(#{text(n.receiver)}, [#{xs}]) { |__sr_k, __sr_a, __sr_b| #{b.name}.call(__sr_k, __sr_a, __sr_b) } : #{text(n.receiver)}.#{n.name}(#{xs}, &#{b.name}))"
      end
    end

    # このファイルのクラスも持つ名前の `x.merge(o) { … }`。受け手が Hash のときだけ書き下す
    def merge_own(n, as, kh)
      return if as.any?(Prism::SplatNode) || kh && (as.size > 1 || !named_only?(kh)) || n.block.location.length > 400 || merge_blocked?(n.name)
      return if heredocs_in?(n) || descendants(n.block).any? { |x| x.is_a?(Prism::CallNode) && MERGES.include?(x.name) && x.block } || !flat_block?(n.block)

      r, xs = temp, temp
      @used |= [n.name]
      @edits[n] = lambda do
        list = kh ? hash_text(kh.elements) : as.map { text(_1) }.join(", ")
        "(#{r} = (#{text(n.receiver)}); #{xs} = [#{list}]; #{r}.is_a?(Hash) ? #{PREFIX}#{n.name}(#{r}, #{xs}) #{text(n.block)} : #{r}.#{n.name}(#{kept_args(as, kh, xs)}) #{flat(text(n.block))})"
      end
    end

    # `a: 1` の形だけのキーワード引数か
    def named_only?(kh) = kh.elements.all? { |e| e.is_a?(Prism::AssocNode) && e.key.is_a?(Prism::SymbolNode) && e.key.unescaped.match?(/\A[a-z_]\w*\z/) } && kh.elements.map { _1.key.unescaped }.uniq.size == kh.elements.size

    # 変数 xs に置いた引数を渡し直す文面。キーワード引数は、キーワード引数のまま渡す
    def kept_args(as, kh, xs)
      return kh.elements.map { |e| "#{e.key.unescaped}: #{xs}[0][:#{e.key.unescaped}]" }.join(", ") if kh

      as.each_index.map { "#{xs}[#{_1}]" }.join(", ")
    end

    # 2つ目の枝に書くブロック。行の数が変わらないように、1行にする
    def flat(block) = block.include?("\n") ? one_line("f #{block}").byteslice(2..) : block

    def flat_block?(b)
      flat(b.slice)
      true
    rescue GiveUp
      false
    end

    # 受け手・引数・ブロックを変数に置いて、Hash のときだけ書き下す。このファイルのクラスが同じ名前のメソッドを持っていれば、
    # Hash でない受け手には、もとの呼び出しをする
    def merge_any(n, as, kh)
      return if [n.receiver, *as, n.block.expression].any? { |x| descendants(x).any? { |d| d.is_a?(Prism::BlockNode) && !d.equal?(n.block) && heredocs_in?(d) } }
      return if kh && (as.size > 1 || kh.elements.any? { !_1.is_a?(Prism::AssocNode) || _1.value.nil? || _1.value.is_a?(Prism::ImplicitNode) })
      return if merge_blocked?(n.name)

      own = merge_named?(n.name)
      return if own && (as.any?(Prism::SplatNode) || kh && !named_only?(kh))

      r, xs, b = temp, temp, temp
      @used |= [n.name]
      @edits[n] = lambda do
        list = kh ? hash_text(kh.elements) : as.map { text(_1) }.join(", ")
        other = own ? "#{r}.#{n.name}(#{kept_args(as, kh, xs)}, &#{b})" : "#{r}.#{n.name}"
        "(#{r} = (#{text(n.receiver)}); #{xs} = [#{list}]; #{b} = (#{text(n.block.expression)}); " \
          "!#{r}.is_a?(Hash) ? #{other} : #{b}.nil? ? #{PREFIX}#{n.name}(#{r}, #{xs}) { |_, _, __sr_b| __sr_b } : " \
          "#{b}.is_a?(Proc) ? #{PREFIX}#{n.name}(#{r}, #{xs}) { |__sr_k, __sr_a, __sr_b| #{b}.call(__sr_k, __sr_a, __sr_b) } : #{PREFIX}out_of_model(\"#{n.name} with a block that is not a Proc\"))"
      end
    end

    # 2つの枝に書いても、文面が増えすぎず、先に見る b の値を変えないもの
    def simple_operand?(n) = n.location.length < 60 && descendants(n).none? { |x| x.class.name.match?(/Block|Def|Lambda|LocalVariable.*Write/) }

    MERGES = %i[merge merge! update].freeze

    # `merge` などの名前を、受け手の値のクラスが持っているかもしれないか。トップレベルの def は private なので、受け手のある呼び出しでは Hash の
    # メソッドより先に見つからない
    def merge_named?(name)
      return false unless @named.include?(name)

      hidden_name?(name) || @nodes.grep(Prism::DefNode).select { _1.name == name }.then { |ds| ds.empty? || ds.any? { |d| d.receiver || !@parent[@parent[d]].is_a?(Prism::ProgramNode) } }
    end
    MERGE_UNSAFE = /\b(?:equal\?|object_id|__id__)/n

    # 組み込みのクラスに書いた def が、書き下した merge の動きを変えるか（トップレベルの def は、受け手のある呼び出しに関わらない）
    def merge_blocked?(k)
      # 同一性で比べる Hash では、eql? のキーが表のキーとは限らない
      return true if code.match?(MERGE_UNSAFE) && code.match?(/\bcompare_by_identity\b/n)

      @opened ||= core_defs.select { |m| merge_named?(m) }
      ([k, :keys, :find, :frozen?, :eql?] + DEFS[k][2] + DEFS[:merge_all][2]).intersect?(@opened)
    end

    # キーの hash・eql? を、このファイルが定義していて、呼ばれる回数が見えうるか
    def hashed?
      return @hashed if defined?(@hashed)

      defs = @nodes.grep(Prism::DefNode).select { |d| %i[hash eql? ==].include?(d.name) }
      @hashed = (@named.include?(:hash) || @named.include?(:eql?)) &&
                !(%i[hash eql?].all? { |m| !@named.include?(m) || defs.any? { _1.name == m } } && %i[hash eql?].none? { |m| hidden_name?(m) } && defs.all? { |d| quiet?(d) })
    end

    # 名前 m が、def と呼び出しのほか（`define_method(:hash)`・`alias`・attr_reader など）にも書いてあるか
    def hidden_name?(m) = @nodes.any? { |x| (x.is_a?(Prism::SymbolNode) || x.is_a?(Prism::StringNode)) && x.unescaped == m.to_s }

    def attr_names(m) = @nodes.grep(Prism::CallNode).select { _1.name == m }.flat_map { |c| (c.arguments&.arguments || []).grep(Prism::SymbolNode).map { _1.unescaped.to_sym } }

    # 何度呼んでも、値のほかには何も見えない def か
    QUIET = %i[hash eql? == != equal? is_a? instance_of? kind_of? class nil? ! + - * % ^ & | [] size length to_s to_i ord].freeze
    def quiet?(d)
      own = @nodes.grep(Prism::DefNode)
      readers = attr_names(:attr_reader) + attr_names(:attr_accessor) - own.map(&:name)
      known = QUIET - (@named - %i[hash eql? ==])
      # 読む変数が後から変わると、ブロックの前と後で別のキーになる
      written = attr_names(:attr_accessor) + attr_names(:attr_writer) + own.reject { _1.name == :initialize }.flat_map { |o| descendants(o).filter_map { |x| x.name.to_s.delete_prefix("@").to_sym if x.class.name.match?(/InstanceVariable.*(?:Write|Target)/) } }
      d.body && descendants(d.body).all? do |x|
        next false if (x.is_a?(Prism::CallNode) || x.is_a?(Prism::InstanceVariableReadNode)) && written.include?(x.name.to_s.delete_prefix("@").to_sym)

        case x
        when Prism::CallNode then x.block.nil? && known.include?(x.name) || (readers.include?(x.name) && x.arguments.nil?) || x.slice == "GC.start"
        when Prism::StatementsNode, Prism::ParenthesesNode, Prism::ArgumentsNode, Prism::InstanceVariableReadNode, Prism::LocalVariableReadNode, Prism::ConstantReadNode, Prism::SelfNode,
             Prism::IntegerNode, Prism::StringNode, Prism::SymbolNode, Prism::ArrayNode, Prism::AndNode, Prism::OrNode, Prism::TrueNode, Prism::FalseNode, Prism::NilNode then true
        else false
        end
      end
    end

    # ブロックが、止まったままになったり、キーの中身を書き換えたりしないか
    def merge_block?(n) = !code.match?(/\bFiber\b/n) && !key_changed?(n)

    # ブロックが、Hash のキーに使う変数の中身を書き換えるか
    def key_changed?(n, body = descendants(n.block))
      keys = @nodes.flat_map { |x| x.is_a?(Prism::AssocNode) ? [x.key] : [] }.grep(Prism::LocalVariableReadNode).map(&:name)
      body.any? { |x| x.is_a?(Prism::CallNode) && x.receiver.is_a?(Prism::LocalVariableReadNode) && keys.include?(x.receiver.name) }
    end

    KERNEL = %i[p puts print raise format sprintf lambda proc loop rand].freeze

    # `C.class_eval { … }` のブロックが、変わった self を使わず、何も定義しないか
    def selfless?(n)
      return false unless n.receiver.is_a?(Prism::ConstantReadNode) && !CORE_NAMES.include?(n.receiver.name)

      own = @nodes.grep(Prism::DefNode).select { |d| singleton_def?(d) }.map(&:name)
      descendants(n.block).none? do |x|
        case x
        when Prism::SelfNode, Prism::DefNode, Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode, Prism::ConstantWriteNode, Prism::AliasMethodNode, Prism::UndefNode, Prism::YieldNode then true
        when Prism::CallNode then x.receiver.nil? && (!KERNEL.include?(x.name) || @named.include?(x.name) || own.include?(x.name))
        else x.class.name.match?(/InstanceVariable|ClassVariable|Super/)
        end
      end
    end

    def simple_block?(b)
      descendants(b).all? do |x|
        x.is_a?(Prism::CallNode) ? x.receiver && x.block.nil? && SIMPLE.include?(x.name) && !@named.include?(x.name) && descendants(x).none?(Prism::StringNode) : [Prism::BlockNode, Prism::BlockParametersNode, Prism::ParametersNode, Prism::RequiredParameterNode, Prism::StatementsNode, Prism::ArgumentsNode, Prism::IntegerNode, Prism::StringNode].any? { |k| x.is_a?(k) } || (x.is_a?(Prism::LocalVariableReadNode) && x.depth.zero?)
      end
    end

    def kernel_call(n, as)
      case n.name
      when :fail
        # `raise` の別の名前
        @edits[n] = -> { "raise".b + render(n.message_loc.end_offset, n.location.end_offset, n.compact_child_nodes) } unless @named.include?(:fail) || n.variable_call?
      when :send, :__send__
        # クラスのメソッドの中の `send(m, …)` は `self.send(m, …)`
        @edits[n] = -> { "self.#{inner(n)}" } if instance_self?(n) && !@named.include?(n.name) && !as.empty? && !code.match?(/\binstance_(?:eval|exec)\b/n)
      when :to_enum, :enum_for
        # `return to_enum(:each) unless block_given?`。ブロックなしで呼ばれなければ通らない
        up = @parent[n]
        up = @parent[up] while up.is_a?(Prism::ArgumentsNode) || up.is_a?(Prism::StatementsNode) || up.is_a?(Prism::ReturnNode)
        guard = up.is_a?(Prism::UnlessNode) || up.is_a?(Prism::IfNode) ? up.predicate.slice : nil
        @edits[n] = -> { "#{PREFIX}out_of_model(\"#{n.name} of a method in this file\")" } if guard&.match?(/\bblock_given\?|\A!?\w+(?:\.nil\?)?\z/) && as.none? { |a| a.is_a?(Prism::SplatNode) } && !@named.include?(n.name)
      end
    end

    # 差し替えていない $stdout・STDOUT か
    def stream?(r)
      return false unless (r.is_a?(Prism::GlobalVariableReadNode) && r.name == :$stdout) || (r.is_a?(Prism::ConstantReadNode) && r.name == :STDOUT)

      @plain_output = !code.match?(/\$stdout\s*=[^=~]|\$stdout\s*,|reopen|\bclass IO\b|STDOUT\s*=[^=~]|\$>|\b(?:fork|spawn|trap|popen|exec|system|undef_method|remove_method)\b|`/n) if @plain_output.nil?
      @plain_output
    end

    # `$stdout.puts(x)` は `puts(x)`。`flush` などは、値を使わなければ何もしない
    def output_call(n, as)
      case n.name
      when :puts, :print, :printf
        return if @named.include?(n.name) || n.block || (n.name == :print && as.empty?)

        @edits[n] = -> { "#{n.name}#{render(n.message_loc.end_offset, n.location.end_offset, n.compact_child_nodes - [n.receiver])}" }
      when :flush, :fsync, :fdatasync then @edits[n] = -> { "nil" } if as.empty? && n.block.nil? && unused?(n)
      when :sync= then @edits[n] = -> { "(#{text(as[0])})" } if as.size == 1
      end
    end

    # 値を使わない文か
    def unused?(n)
      up = @parent[n]
      up.is_a?(Prism::StatementsNode) && (!up.body.last.equal?(n) || @parent[up].is_a?(Prism::ProgramNode))
    end

    # n の self が、このファイルのクラスのオブジェクトか
    def instance_self?(n)
      d = enclosing(n, Prism::DefNode)
      !d.nil? && d.receiver.nil? && !owner_class(d).nil? && !singleton_def?(d) && !CORE_NAMES.include?(owner_class(d).name)
    end

    def constant_call(n, as, kh)
      name = n.receiver.name
      return if @nodes.grep(Prism::ClassNode).any? { |c| c.name == name }

      if name == :Hash && n.name == :[] && n.block.nil? && as.none? { |a| a.is_a?(Prism::SplatNode) }
        if as.empty? then @edits[n] = -> { "({})" }
        elsif kh then @edits[n] = -> { "({#{pairs_text(kh.elements)}})" } if as.size == 1 && kh.elements.all?(Prism::AssocNode)
        elsif as.size == 1 && @src.include?("to_ary") then nil
        elsif as.size == 1 then use(n, :hash_of) { "#{PREFIX}hash_of(#{text(as[0])})" }
        elsif as.size.even? then @edits[n] = -> { "({#{as.each_slice(2).map { |k, v| "#{text(k)} => #{text(v)}" }.join(", ")}})" }
        end
      elsif name == :Integer && n.name == :sqrt && as.size == 1 && kh.nil? && n.block.nil? && !as[0].is_a?(Prism::SplatNode)
        use(n, :isqrt) { "#{PREFIX}isqrt(#{text(as[0])})" }
      elsif name == :Array && n.name == :new && n.block.nil? && kh.nil? && as.size == 2 && as.none? { |a| a.is_a?(Prism::SplatNode) } && (!read_only?(as[1]) && !as[1].is_a?(Prism::ConstantReadNode) || as[1].is_a?(Prism::ArrayNode) || as[1].is_a?(Prism::HashNode))
        @edits[n] = -> { (t, v = temp, temp) && "(#{t} = (#{text(as[0])}); #{v} = (#{text(as[1])}); Array.new(#{t}, #{v}))" }
      elsif name == :Math && %i[lgamma frexp].include?(n.name) && n.block.nil? && kh.nil? && as.size == 1 && !as[0].is_a?(Prism::SplatNode) && !read_only?(as[0])
        @edits[n] = -> { (t = temp) && "(#{t} = (#{text(as[0])}); Math.#{n.name}(#{t}))" }
      end
    end
  end

  # 1つのオブジェクト・クラスにメソッドを足す def。どれもトップレベルに書いたものだけ。
  #
  #   `def C.f(…)`                     → `class C; def self.f(…); …; end`（ReopenPass が元のクラスにまとめる）
  #   `o = Object.new` と `def o.f(…)` → `class Object__sr_1; end; o = Object__sr_1.new` と `class Object__sr_1; def f(…); …; end`
  #   main の `def self.f(…)`          → `def f(…)`
  class SingletonPass < Pass
    include HiddenClass
    include AddressText

    # クラスの名前や、メソッドのありかを見せるもの
    SHOWN = /\b(?:singleton_class|singleton_methods|define_singleton_method|singleton_method|instance_eval|instance_exec|class_eval|ancestors|instance_methods|methods|public_methods|source_location|method_missing|respond_to_missing\?|instance_of\?|remove_method|Marshal|super_method|Ractor|ObjectSpace)(?!\w)|class\s*<<(?!\s*(?:self\b|[A-Z]))/n

    private

    def plan
      defs = @nodes.grep(Prism::DefNode).select { |n| n.receiver && @parent[@parent[n]].is_a?(Prism::ProgramNode) }
      @nodes.grep(Prism::SingletonClassNode).each { |n| singleton_class(n) }
      return if defs.empty?

      # `def C.f` は、クラスを開いて書く `def self.f` と同じ。ほかの形は、別のクラスやトップレベルの def にするので、その違いが見えないときだけ
      shown = code.match?(SHOWN) || shown_copy?(defs) || @nodes.grep(Prism::CallNode).any? { |n| n.name == :extend && !n.receiver.nil? && !n.receiver.is_a?(Prism::ConstantReadNode) }
      groups = defs.group_by { |d| d.receiver.is_a?(Prism::SelfNode) ? :self : d.receiver.respond_to?(:name) ? d.receiver.name : nil }
      left = groups.reject do |name, ds|
        case ds[0].receiver
        when Prism::ConstantReadNode then class_defs(name, ds)
        when Prism::SelfNode then main_defs(ds) unless shown
        end
      end
      objects(left) unless shown || code.match?(/\bsuperclass\b|\bsubclasses\b/n)
    end

    # `o.dup`・`o.clone` のほかの写し（どのオブジェクトの写しかわからない）か、値への `prepend` があるか
    def shown_copy?(defs)
      objects = defs.filter_map { |d| d.receiver.name if d.receiver.is_a?(Prism::LocalVariableReadNode) }
      return true if @nodes.grep(Prism::SymbolNode).any? { |n| %w[dup clone prepend].include?(n.unescaped) }

      @nodes.grep(Prism::CallNode).any? do |n|
        case n.name
        when :prepend then n.receiver || ![Prism::ClassNode, Prism::ModuleNode].any? { @parent[@parent[n]].is_a?(_1) }
        when :dup, :clone then !(n.receiver.is_a?(Prism::LocalVariableReadNode) && objects.include?(n.receiver.name) && n.arguments.nil? && n.block.nil? && !n.safe_navigation? && enclosing(n, Prism::DefNode, Prism::BlockNode, Prism::LambdaNode).nil?)
        end
      end
    end

    # 足したクラスの値 o の写し。`dup` は足したメソッドを写さないので、元のクラス up の新しい値。`clone` は写すので、足したクラス c の新しい値。インスタンス変数があるものは扱わない
    def copies(name, c, up, w, ds)
      @nodes.grep(Prism::CallNode).select { |n| %i[dup clone].include?(n.name) && n.receiver.name == name }.each do |n|
        # clone は、そのときまでに足したメソッドを写す
        raise GiveUp if n.name == :clone && ds.any? { |d| d.location.start_offset > n.location.start_offset }
        raise GiveUp if [*lineage(up, w), *ds].any? { |k| descendants(k).any? { |x| x.class.name.include?("InstanceVariable") || x.is_a?(Prism::DefNode) && x.name.start_with?("initialize") || x.is_a?(Prism::CallNode) && x.name.start_with?("attr") } } || code.match?(/instance_variable_set|\bfr(?:ee|o)ze/n)

        @edits[n] = -> { "#{n.name == :clone ? c : up}.new" }
      end
    end

    # up とその上のクラスの本体。include したモジュールも見る
    def lineage(up, at)
      return [] if up == :Object

      cs = opened(up, at)
      mixed = cs.flat_map { |c| descendants(c).select { |n| n.is_a?(Prism::CallNode) && %i[include prepend].include?(n.name) } }.any?
      cs + (mixed ? @nodes.grep(Prism::ModuleNode) : []) + cs.filter_map(&:superclass).flat_map { lineage(_1.name, at) }
    end

    # `def o.f`。書き換えられなければ、ここで足した書き換えだけを取り消す
    def objects(groups)
      kept = @edits.dup
      hidden = {}
      # 自作の to_s がないクラス
      @bare = []
      @heads = Hash.new { |h, k| h[k] = [] }.compare_by_identity
      groups.each { |name, ds| object_defs(name, ds, hidden) if ds[0].receiver.is_a?(Prism::ConstantReadNode) || ds[0].receiver.is_a?(Prism::LocalVariableReadNode) }
      return if hidden.empty?

      hide_classes(hidden, @bare)
      @heads.each do |home, heads|
        before = @edits[home] || -> { inner(home) }
        @edits[home] = -> { first, after = heads.partition { |x| x.start_with?("class Object") }; [*first, instance_exec(&before), *after].join("; ".b) }
      end
    rescue GiveUp
      @edits.replace(kept)
    end

    def inside(d) = render(d.name_loc.start_offset, d.location.end_offset, d.compact_child_nodes - [d.receiver])

    # トップレベルの `class << C; …; end` は `class C; class << self; …; end; end`
    def singleton_class(n)
      return unless @parent[@parent[n]].is_a?(Prism::ProgramNode) && n.expression.is_a?(Prism::ConstantReadNode) && (cs = opened(n.expression.name, n)) && same_constants?(cs, [n])

      word = cs[0].is_a?(Prism::ModuleNode) ? "module" : "class"
      @edits[n] = -> { "#{word} #{n.expression.name}; class << self".b + render(n.expression.location.end_offset, n.location.end_offset, n.compact_child_nodes - [n.expression]) + "; end".b }
    end

    # トップレベルで、文 at より前から開いている、このファイルのクラス（かモジュール）name の本体。決まらなければ nil
    def opened(name, at)
      cs = @nodes.of(Prism::ClassNode, Prism::ModuleNode).select { |n| (n.is_a?(Prism::ClassNode) || n.is_a?(Prism::ModuleNode)) && n.constant_path.is_a?(Prism::ConstantReadNode) && n.name == name }
      return if cs.empty? || CORE_NAMES.include?(name) || cs.map(&:class).uniq.size != 1 || cs[0].location.start_offset > at.location.start_offset || cs.any? { |c| !@parent[@parent[c]].is_a?(Prism::ProgramNode) }

      cs
    end

    # クラス cs の中の定数は、`def C.f` の本体からは見えない。クラス変数の持ち主も違う
    def same_constants?(cs, ds)
      inner = cs.flat_map { |c| descendants(c) }.filter_map { |n| n.name if n.is_a?(Prism::ConstantWriteNode) || ((n.is_a?(Prism::ClassNode) || n.is_a?(Prism::ModuleNode)) && !cs.include?(n)) }
      ds.none? { |d| descendants(d).any? { |n| (n.is_a?(Prism::ConstantReadNode) && inner.include?(n.name)) || n.class.name.include?("ClassVariable") } }
    end

    def class_defs(name, ds)
      cs = opened(name, ds[0])
      return unless cs && same_constants?(cs, ds)

      word = cs[0].is_a?(Prism::ModuleNode) ? "module" : "class"
      ds.each { |d| @edits[d] = -> { "#{word} #{name}; def self.".b + inside(d) + "; end".b } }
    end

    # `o = K.new(…)`・`O = Object.new` の後の `def o.f`。値を、K を継承したクラスのものにする。hidden に、そのクラスと K の名前を足す
    def object_defs(name, ds, hidden)
      writes = @nodes.select { |n| n.respond_to?(:name) && n.name == name && n.class.name.match?(/(?:LocalVariable|::Constant(?!Path)\w*)(?!Read)(?<!Read)(?:\w*Write|Target|Parameter)/) }
      w = writes[0]
      return unless writes.size == 1 && (w.is_a?(Prism::LocalVariableWriteNode) || w.is_a?(Prism::ConstantWriteNode)) && @parent[@parent[w]].is_a?(Prism::ProgramNode)
      return if ds.any? { |d| d.location.start_offset < w.location.start_offset } || w.is_a?(Prism::ConstantWriteNode) && CORE_NAMES.include?(name)
      return unless object_new?(w.value) || own_new?(w.value) && home_first?(opened(w.value.receiver.name, w)[0])

      up = w.value.receiver.name
      c = "#{up}#{temp}"
      hidden[c] = up
      @bare << c unless ds.any? { _1.name == :to_s } || up != :Object && opened(up, w).any? { |k| k.body.is_a?(Prism::StatementsNode) && k.body.body.any? { |d| d.is_a?(Prism::DefNode) && d.receiver.nil? && d.name == :to_s } }
      shown = address_inspect(up, ivars: ds.any? { |d| descendants(d).any? { _1.class.name.include?("InstanceVariable") } }) unless ds.any? { _1.name == :inspect }
      head = up == :Object ? "class #{c}; attr_writer :#{PREFIX}w;#{shown} end" : "class #{c} < #{up};#{shown} end"
      # `x.class` の書き換えがクラスの名前を書くので、K のすぐ後（Object なら先頭）で作る
      home = up == :Object ? @root.statements.body[0] : opened(up, w)[0]
      @heads[home] << head
      @edits[w] = -> { "#{name} = #{c}".b + render(w.value.receiver.location.end_offset, w.value.location.end_offset, w.value.compact_child_nodes - [w.value.receiver]) }
      copies(name, c, up, w, ds)
      ds.each { |d| @edits[d] = -> { "class #{c}; def ".b + inside(d) + "; end".b } }
    end

    # 足すクラスの名前は、`x.class` などの書き換えが書く。クラスを作る前に、そこが動かないか
    def home_first?(home)
      at = home.location.start_offset
      early = @nodes.grep(Prism::CallNode).select { |n| n.location.start_offset < at }
      loose = early.reject { |n| enclosing(n, Prism::DefNode) }
      # 定義の外の `x.class`・`x.to_s` は、クラスを作る前に動き終わるので、書き換えない（early_class?）
      early = early.reject { |n| early_class?(n, at) }
      # 定義のほかに何も呼ばなければ、def の中身は動かない
      early = loose if loose.all? { |n| DEFINING.include?(n.name) || %i[undef_method remove_method].include?(n.name) || n.receiver.is_a?(Prism::ConstantReadNode) && { new: :Struct, define: :Data }[n.name] == n.receiver.name }
      early.none? { |n| %i[class to_s].include?(n.name) }
    end

    def hidden_at?(c, n) = @heads.none? { |home, heads| heads.any? { _1.start_with?("class #{c};", "class #{c} ") } && early_class?(n, home.location.start_offset) }

    def early_class?(n, at) = %i[class to_s].include?(n.name) && n.location.start_offset < at && enclosing(n, Prism::DefNode, Prism::BlockNode, Prism::LambdaNode).nil?

    def object_new?(v) = v.is_a?(Prism::CallNode) && v.name == :new && v.receiver.is_a?(Prism::ConstantReadNode) && v.receiver.name == :Object && v.arguments.nil? && v.block.nil?

    # このファイルのふつうのクラスの `K.new(…)`。作るものは、K を継承した空のクラスの値にしても変わらない
    def own_new?(v)
      return false unless v.is_a?(Prism::CallNode) && v.name == :new && v.receiver.is_a?(Prism::ConstantReadNode) && plain_class?(v.receiver.name, v)

      @nodes.grep(Prism::DefNode).none? { |n| %i[new allocate inherited].include?(n.name) }
    end

    # 上のクラスもこのファイルのクラスか
    def plain_class?(name, at)
      cs = opened(name, at)
      cs && cs[0].is_a?(Prism::ClassNode) && cs.filter_map(&:superclass).all? { |up| up.is_a?(Prism::ConstantReadNode) && up.name != name && plain_class?(up.name, cs[0]) }
    end

    # main のメソッドを、受け手なしか self. でだけ、クラスの外から呼ぶとき
    def main_defs(ds)
      ds.group_by(&:name).each do |name, same|
        next if @nodes.grep(Prism::DefNode).any? { |n| n.name == name && !same.include?(n) } || Object.method_defined?(name) || Object.private_method_defined?(name) || !name.match?(/\A[a-z_]\w*[?!]?\z/)
        next if @nodes.of(Prism::SymbolNode, Prism::StringNode).any? { |n| (n.is_a?(Prism::SymbolNode) || n.is_a?(Prism::StringNode)) && n.unescaped == name.to_s }

        calls = @nodes.grep(Prism::CallNode).select { |n| n.name == name }
        next unless calls.all? { |n| (n.receiver.nil? || n.receiver.is_a?(Prism::SelfNode)) && enclosing(n, Prism::ClassNode, Prism::ModuleNode).nil? }
        # トップレベルの def の中の self は、main でないことがある
        next if same.any? { |d| descendants(d).any? { |n| n.is_a?(Prism::SuperNode) || n.is_a?(Prism::ForwardingSuperNode) } }

        same.each { |d| @edits[d] = -> { "def ".b + inside(d) } }
        calls.each { |n| @edits[n] = -> { render(n.message_loc.start_offset, n.location.end_offset, n.compact_child_nodes - [n.receiver]) } if n.receiver }
      end
    end
  end

  # ブロックを渡す `C.new(…) { … }`。initialize をふつうのメソッドにして、`C.new` で作ったオブジェクトに呼ぶ。
  class InitPass < Pass
    HIDDEN = /\b(?:allocate|define_method|instance_method|class_eval|method_missing|initialize_copy|initialize_dup|Class\.new|superclass|subclasses|freeze|frozen\?|prepend|Marshal|private|protected|method)\b|&:new\b|:new\b|\bself\.new\b/n

    private

    def plan
      classes = @nodes.grep(Prism::ClassNode).group_by(&:name)
      news = @nodes.grep(Prism::CallNode).select { |n| n.name == :new }
      return unless news.any? { |n| n.block && n.receiver.is_a?(Prism::ConstantReadNode) && classes.key?(n.receiver.name) }
      # リテラルの freeze は、オブジェクトに届かない
      return if code.gsub(/[\]})]\.freeze\b/n, "").match?(HIDDEN)
      # `instance_eval` のブロックは、レシーバなしで initialize を呼べる。引数が文字列なら中身は見えない
      return if @nodes.grep(Prism::CallNode).any? { |n| (n.name == :initialize || (n.name == :instance_eval && n.block.nil?)) }

      family = families(classes)
      family.uniq(&:__id__).each do |names|
        mine = news.select { |n| n.receiver.is_a?(Prism::ConstantReadNode) && names.include?(n.receiver.name) }
        next unless mine.any?(&:block)
        # 受け手のクラスが文面で決まらない new は、受け手を見て呼び分ける
        loose = news.reject { |n| n.receiver.is_a?(Prism::ConstantReadNode) && (classes.key?(n.receiver.name) || CORE_NAMES.include?(n.receiver.name)) }
        next if (loose.any? || constants_passed?(names)) && (!told_apart?(loose) || names.any? { |c| classes[c].size != 1 || loose.any? { |n| !settled?(classes[c][0], n) } })

        cs = names.flat_map { |c| classes[c] || [] }
        inits = cs.flat_map { |c| (c.body.is_a?(Prism::StatementsNode) ? c.body.body : []).select { |d| d.is_a?(Prism::DefNode) && d.name == :initialize } }
        next unless inits.size == cs.count { |c| descendants(c).any? { |d| d.is_a?(Prism::DefNode) && d.name == :initialize } }
        next unless names.all? { |c| classes[c]&.size == 1 && plain_parent?(classes[c][0], names) }
        next if inits.any? { |d| supers(d).any? && !inherits_init?(owner_class(d), classes, inits) }
        next if mine.any? { |n| heredocs_in?(n) || (n.block && !passable?(n.block)) || !has_init?(classes[n.receiver.name][0], classes, inits) }

        inits.each { |d| @edits[d] = -> { @src.byteslice(d.location.start_offset, d.name_loc.start_offset - d.location.start_offset) + "#{PREFIX}init".b + render(d.name_loc.end_offset, d.location.end_offset, d.compact_child_nodes) } }
        mine.each { |n| @edits[n] = -> { new_text(n) } }
        made = names.select { |c| has_init?(classes[c][0], classes, inits) }
        # メソッドの中の new は、後ろに書いたクラスを作ってからしか動かない（settled?）
        loose.each { |n| (@loose ||= {}.compare_by_identity)[n] = (@loose[n] || []) + made.select { |c| before?(classes[c][0], n) || enclosing(n, Prism::DefNode) } }
      end
      @loose&.each { |n, made| @edits[n] = -> { told_text(n, made) } if made.any? }
    end

    def new_text(n)
      t = temp
      return broken_text(n, t) if n.block.is_a?(Prism::BlockNode) && breaks(n.block.body).any?

      handed, block = n.block.is_a?(Prism::BlockArgumentNode) ? [n.block, nil] : [nil, n.block]
      args = [n.arguments, handed].compact.map { text(_1) }.join(", ")
      "(#{t} = #{n.receiver.name}.new; #{t}.#{PREFIX}init#{"(#{args})" unless args.empty?}#{" #{text(block)}" if block}; #{t})"
    end

    # どの new も、`==` で受け手のクラスを見分けられるか
    def told_apart?(loose)
      return false if @nodes.grep(Prism::DefNode).any? { |d| (d.name == :new || d.name == :== && (d.receiver || enclosing(d, Prism::SingletonClassNode))) }
      return false if @nodes.grep(Prism::CallNode).any? { |n| %i[send __send__ public_send extend].include?(n.name) && !name_literal?(n.arguments&.arguments&.first) }

      loose.all? { |n| n.block.nil? && !n.safe_navigation? && !heredocs_in?(n) }
    end

    def before?(c, n) = c.location.start_offset < n.location.start_offset

    # 文 n が動くときに、クラス c があるかどうかが文面で決まるか。メソッドやブロックの中は、クラスと def のほかの文がどれも c の後にあるとき
    def settled?(c, n)
      return false unless @parent[@parent[c]].is_a?(Prism::ProgramNode)
      return true if enclosing(n, Prism::DefNode, Prism::BlockNode, Prism::LambdaNode).nil?

      first = @root.statements.body.find { |x| [Prism::DefNode, Prism::ClassNode, Prism::ModuleNode].none? { |k| x.is_a?(k) } }
      before?(c, n) && enclosing(n, Prism::DefNode).nil? || first.nil? || before?(c, first)
    end

    # `k.new(1)`
    def told_text(n, made)
      k, t = temp, temp
      args = n.arguments ? "(#{text(n.arguments)})" : ""
      "(#{made.each_with_index.map { |c, i| "#{c} == #{i.zero? ? "(#{k} = #{n.receiver ? text(n.receiver) : "self"})" : k}" }.join(" || ")} ? (#{t} = #{k}.new; #{t}.#{PREFIX}init#{args}; #{t}) : #{k}.new#{args})"
    end

    # ブロックの `break v` は、`C.new` の値を v にする
    def broken_text(n, t, made = "#{n.receiver.name}.new")
      # ensure の中の next などは、break を取り消す
      raise GiveUp if breaks(n.block.body).any? { |x| ensured?(x, n.block) }

      b = temp
      breaks(n.block.body).each { |x| @edits[x] = -> { "(#{b} = [#{break_value(x)}]; break)" } }
      args = n.arguments ? "(#{text(n.arguments)})" : ""
      "(#{b} = nil; #{t} = #{made}; #{t}.#{PREFIX}init#{args} #{text(n.block)}; #{b}.nil? ? #{t} : #{b}[0])"
    end

    def ensured?(x, block)
      x = @parent[x] until x.equal?(block) || (x.is_a?(Prism::BeginNode) && x.ensure_clause)
      !x.equal?(block)
    end

    def break_value(x)
      as = x.arguments&.arguments || []
      raise GiveUp if as.any? { |a| a.is_a?(Prism::SplatNode) || a.is_a?(Prism::KeywordHashNode) }

      as.empty? ? "nil" : as.size == 1 ? text(as[0]) : "[#{as.map { text(_1) }.join(", ")}]"
    end

    # 継承でつながったクラスの名前の集まり
    def families(classes)
      group = classes.keys.to_h { |c| [c, [c]] }
      classes.each do |name, cs|
        up = cs.filter_map { |c| c.superclass.name if c.superclass.is_a?(Prism::ConstantReadNode) }.first
        next unless up && group.key?(up) && !group[up].equal?(group[name])

        joined = group[up] + group[name]
        joined.each { |c| group[c] = joined }
      end
      group.values
    end

    # クラスを値として渡すところがあるか（`k.new` に届きうる）
    def constants_passed?(names)
      @nodes.grep(Prism::ConstantReadNode).any? do |n|
        next false unless n.is_a?(Prism::ConstantReadNode) && names.include?(n.name)

        up = @parent[n]
        !((up.is_a?(Prism::CallNode) && up.receiver.equal?(n)) || (up.is_a?(Prism::ClassNode)) || up.is_a?(Prism::WhenNode) || (up.is_a?(Prism::ArgumentsNode) && %i[is_a? kind_of? instance_of?].include?(@parent[up].name)))
      end
    end

    def plain_parent?(c, names) = c.constant_path.is_a?(Prism::ConstantReadNode) && (c.superclass.nil? || (c.superclass.is_a?(Prism::ConstantReadNode) && names.include?(c.superclass.name)))

    def supers(d) = descendants(d).select { |x| x.is_a?(Prism::SuperNode) || x.is_a?(Prism::ForwardingSuperNode) }

    def parent_class(c, classes) = c&.superclass ? classes[c.superclass.name]&.first : nil

    def has_init?(c, classes, inits) = !c.nil? && (inits.any? { |d| owner_class(d).equal?(c) } || has_init?(parent_class(c, classes), classes, inits))

    def inherits_init?(c, classes, inits) = has_init?(parent_class(c, classes), classes, inits)

    # `C.new` の値でなく initialize の値になるところで抜けないブロックか、受け取った `&b`
    def passable?(b)
      b.is_a?(Prism::BlockNode) ? breaks(b.body).none?(Prism::RedoNode) : b.expression.is_a?(Prism::LocalVariableReadNode)
    end

    # このブロックから抜ける break
    def breaks(n)
      return [] if n.nil?
      return [n] if n.is_a?(Prism::BreakNode) || n.is_a?(Prism::RedoNode)
      return [] if [Prism::BlockNode, Prism::LambdaNode, Prism::DefNode, Prism::WhileNode, Prism::UntilNode, Prism::ForNode].any? { |k| n.is_a?(k) }

      n.compact_child_nodes.flat_map { |x| breaks(x) }
    end
  end
end
