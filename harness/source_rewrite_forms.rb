# frozen_string_literal: true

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

      own_to_ary = @src.include?("to_ary") || @nodes.any? { |n| n.is_a?(Prism::DefNode) && %i[method_missing respond_to_missing? respond_to?].include?(n.name) }
      @nodes.grep(Prism::MultiWriteNode).each do |n|
        ts = targets(n)
        next unless ts.all? { |t| target?(t) } && !heredocs_in?(n)
        next if ts.all? { |t| t.is_a?(Prism::LocalVariableTargetNode) || t.is_a?(Prism::InstanceVariableTargetNode) } && n.rest.nil? && (!used?(n) || pairs?(n))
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
    def pairs?(n) = bare?(n) && n.value.elements.size == n.lefts.size && n.lefts.size > 1 && n.lefts.map(&:name).uniq.size == n.lefts.size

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
        if r.is_a?(Array); k.is_a?(Integer) ? (k < r.size && k >= -r.size ? r[k] : yield(k)) : __sr_out_of_model("Array#fetch with a block and an index that is not an Integer")
        elsif r.is_a?(Hash); r.key?(k) ? r[k] : yield(k)
        else r.fetch(k)
        end
      RUBY
      merge_all: ["h, os", <<~RUBY, %i[each key? [] []= merge]],
        os.each { |o| (o.is_a?(Hash) ? o : {}.merge(o)).each { |k, v| h[k] = h.key?(k) ? yield(k, h[k], v) : v } }
        h
      RUBY
      update: ["h, os", "h.update({}); __sr_merge_all(h, os) { |k, a, b| yield(k, a, b) }", %i[update], %i[merge_all]],
      merge!: ["h, os", "h.merge!({}); __sr_merge_all(h, os) { |k, a, b| yield(k, a, b) }", %i[merge!], %i[merge_all]],
      merge: ["h, os", "__sr_merge_all(h.merge({}), os) { |k, a, b| yield(k, a, b) }", %i[merge], %i[merge_all]],
      product: ["r, ps", "ps.each { |x| yield(x) }; r", %i[each]],
      lines: ["s", "s.lines.map { |l| l.end_with?(\"\\n\") ? l.chomp : l }", %i[lines map end_with? chomp]],
      each_line: ["s", "s.is_a?(String) ? __sr_lines(s).each { |l| yield(l) } : __sr_out_of_model(\"each_line(chomp: true) of a value other than a String\"); s", %i[each], %i[lines]],
      round_even: ["x", "f = x.floor; x - f == 0.5 ? (f.even? ? f : f + 1) : x.round", %i[floor - == even? + round]],
      round_down: ["x", "f = x.floor; x - f == 0.5 ? (x > 0 ? f : f + 1) : x.round", %i[floor - == > + round]],
      clone: ["x", "x.frozen? ? x.dup.freeze : x.dup", %i[frozen? dup freeze]],
      unfrozen: ["x", '(x.nil? || x == true || x == false || x.is_a?(Symbol) || x.is_a?(Numeric)) && raise(ArgumentError, "can\'t unfreeze #{x.class}"); x.dup', %i[nil? == class dup]],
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
      Rational: ["x", "Rational(x); rescue ArgumentError, TypeError, ZeroDivisionError; nil", %i[]],
      Complex: ["x", "Complex(x); rescue ArgumentError, TypeError; nil", %i[]]
    }.freeze
    # キーワード引数を持たず、`k: v` をまとめた Hash を最後の引数にするメソッド
    TAKES_VALUES = %i[push append unshift prepend insert include? member? index rindex find_index delete count].freeze
    CLONED = /\b(?:initialize_clone|initialize_dup|singleton_class|define_singleton_method|singleton_methods|extend|instance_eval|class_eval|allocate|Class\.new|Module\.new|ObjectSpace|OpenStruct|\w*Queue)\b|\bclass\s*<<\s*(?!self\b)/n

    private

    def plan
      return if helpers_redefined? || @src.include?("BasicObject") || @root.statements.body.empty?

      @named = @nodes.flat_map do |n|
        case n
        when Prism::DefNode then [n.name]
        when Prism::CallNode then n.receiver.nil? && %i[attr_reader attr_accessor define_method alias_method def_delegator def_delegators].include?(n.name) || %i[new define].include?(n.name) ? (n.arguments&.arguments || []).grep(Prism::SymbolNode).map { _1.unescaped.to_sym } : []
        when Prism::AliasMethodNode then [n.new_name.unescaped.to_sym]
        else []
        end
      end.uniq
      @used = []
      @nodes.grep(Prism::CallNode).each { |n| call(n) unless n.safe_navigation? || heredocs_in?(n) }
      return if @used.empty? && !@object

      prepend_definitions { @used.flat_map { |k| [*DEFS[k][3], k] }.uniq.map { |k| definition(k) }.join + (@object ? "class Object#{PREFIX}new; attr_writer :#{PREFIX}w; end;" : "") }
    end

    def definition(k)
      params, code = DEFS[k]
      "def #{PREFIX}#{k}(#{params}); #{code.lines.map(&:strip).join("; ")}; end;"
    end

    # k の定義を使ってよいか。受け手がこのファイルのクラスの値かもしれなければ使わない
    def usable?(k, name)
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
      @edits[n] = blk
    end

    def call(n)
      as = n.arguments&.arguments || []
      kh = as.last if as.last.is_a?(Prism::KeywordHashNode)
      block = n.block.is_a?(Prism::BlockNode)
      return kernel_call(n, as, kh) if n.receiver.nil?
      return output_call(n, as) if stream?(n.receiver)
      return constant_call(n, as, kh) if n.receiver.is_a?(Prism::ConstantReadNode) && CORE_NAMES.include?(n.receiver.name)
      return if n.receiver.slice == "ENV"
      return keyword_call(n, as, kh) if kh
      return if as.any? { |a| a.is_a?(Prism::SplatNode) || a.is_a?(Prism::BlockArgumentNode) || a.is_a?(Prism::ForwardingArgumentsNode) }

      case n.name
      when :fetch then use(n, :fetch) { "#{PREFIX}fetch(#{text(n.receiver)}, #{text(as[0])}) #{text(n.block)}" } if block && as.size == 1 && !hashed?
      when :merge, :merge!, :update
        use(n, n.name) { "#{PREFIX}#{n.name}(#{text(n.receiver)}, [#{as.map { |a| text(a) }.join(", ")}]) #{text(n.block)}" } if block && !as.empty? && !hashed? && merge_block?(n)
      when :product
        use(n, :product) { (t = temp) && "(#{t} = (#{text(n.receiver)}); #{PREFIX}product(#{t}, #{t}.product(#{as.map { |a| text(a) }.join(", ")})) #{text(n.block)})" } if block
      when :clone then clone_call(n, nil) if as.empty? && n.block.nil?
      when :each_pair
        # Hash の each_pair は each の別の名前。Enumerator の inspect だけが違うので、すぐ次のメソッドを呼ぶ形だけ
        up = @parent[n]
        chained = up.is_a?(Prism::CallNode) && n.equal?(up.receiver) && %i[to_a map with_index next each_with_index select each_with_object with_object to_h first].include?(up.name)
        @edits[n] = -> { "#{text(n.receiver)}.each" } if chained && as.empty? && n.block.nil? && !@named.include?(:each_pair) && !code.match?(/\b(?:Struct|OpenStruct|Data)\b/n)
      end
    end

    # キーの hash・eql? を、このファイルが定義している（呼ばれる回数が変わる）
    def hashed? = @named.include?(:hash) || @named.include?(:eql?)

    # ブロックが、渡るキーの同一性を見たり、足している Hash からキーを消したりしないか
    def merge_block?(n) = !code.match?(/\b(?:equal\?|object_id|__id__|Fiber\b)/n) && !key_changed?(n) && !n.block.slice.match?(/\b(?:delete|delete_if|clear|reject!|select!|filter!|keep_if|shift|replace|compact!|rehash)/)

    # ブロックが、Hash のキーに使う変数の中身を書き換えるか
    def key_changed?(n)
      keys = @nodes.flat_map { |x| x.is_a?(Prism::AssocNode) ? [x.key] : [] }.grep(Prism::LocalVariableReadNode).map(&:name)
      descendants(n.block).any? { |x| x.is_a?(Prism::CallNode) && x.receiver.is_a?(Prism::LocalVariableReadNode) && keys.include?(x.receiver.name) }
    end

    def clone_call(n, freeze)
      return if code.match?(CLONED) || @nodes.any? { |d| d.is_a?(Prism::DefNode) && !d.receiver.nil? && !d.receiver.is_a?(Prism::SelfNode) }

      return @edits[n] = -> { "((#{text(n.receiver)}).dup.freeze)" } if freeze && usable?(:clone, :clone)

      use(n, freeze.nil? ? :clone : :unfrozen) { "#{PREFIX}#{freeze.nil? ? "clone" : "unfrozen"}(#{text(n.receiver)})" }
    end

    # 値の決まったキーワード引数 { 名前 => ノード }（ほかの形なら nil）
    def options(kh)
      return nil unless kh.elements.all? { |e| e.is_a?(Prism::AssocNode) && e.key.is_a?(Prism::SymbolNode) && constant?(e.value) } && !repeated_keys?(kh.elements)

      kh.elements.to_h { |e| [e.key.unescaped, e.value] }
    end

    def keyword_call(n, as, kh)
      return @edits[kh] = -> { "{#{pairs_text(kh.elements)}}" } if TAKES_VALUES.include?(n.name) && !code.match?(/Queue\b/n) && !@named.include?(n.name) && kh.elements.all?(Prism::AssocNode) && !repeated_keys?(kh.elements)

      opts = options(kh) or return
      if n.name == :round && as.size == 2 && opts.keys == ["half"] && as[0].is_a?(Prism::IntegerNode) && !as[0].value.zero? && !@named.include?(:round)
        v = opts["half"]
        @edits[n] = -> { "((#{text(n.receiver)}).round(#{text(as[0])}))" } if v.is_a?(Prism::NilNode) || (v.is_a?(Prism::SymbolNode) && v.unescaped == "up")
        return
      end
      # `round(0, half: m)` は `round(half: m)` と同じ
      return unless as.size == 1 || (as.size == 2 && n.name == :round && as[0].is_a?(Prism::IntegerNode) && as[0].value.zero?)

      key, v = opts.first
      return if opts.size != 1

      case [n.name, key]
      when [:lines, "chomp"], [:each_line, "chomp"]
        return if (n.name == :each_line) != n.block.is_a?(Prism::BlockNode) || (n.name == :lines && n.block) || !v.is_a?(Prism::TrueNode)

        use(n, n.name) { "#{PREFIX}#{n.name}(#{text(n.receiver)})#{" #{text(n.block)}" if n.block}" }
      when [:named_captures, "symbolize_names"]
        return if n.block || @named.include?(n.name)

        @edits[n] = -> { "((#{text(n.receiver)}).named_captures#{".transform_keys(&:to_sym)" if v.is_a?(Prism::TrueNode)})" } if v.is_a?(Prism::TrueNode) || v.is_a?(Prism::FalseNode) || v.is_a?(Prism::NilNode)
      when [:round, "half"]
        mode = v.is_a?(Prism::NilNode) ? "up" : (v.unescaped if v.is_a?(Prism::SymbolNode))
        return if n.block

        case mode
        when "up" then @edits[n] = -> { "((#{text(n.receiver)}).round)" } unless @named.include?(:round)
        when "even", "down" then use(n, :"round_#{mode}") { "#{PREFIX}round_#{mode}(#{text(n.receiver)})" }
        end
      when [:clone, "freeze"]
        return clone_call(n, nil) if v.is_a?(Prism::NilNode)

        clone_call(n, v.is_a?(Prism::TrueNode)) if v.is_a?(Prism::TrueNode) || v.is_a?(Prism::FalseNode)
      end
    end

    def kernel_call(n, as, kh)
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
      when :Rational, :Complex
        opts = kh && options(kh)
        use(n, n.name) { "#{PREFIX}#{n.name}(#{text(as[0])})" } if opts && as.size == 2 && !as[0].is_a?(Prism::SplatNode) && opts.keys == ["exception"] && opts["exception"].is_a?(Prism::FalseNode)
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
      return if @nodes.any? { |c| c.is_a?(Prism::ClassNode) && c.name == name }

      if name == :Hash && n.name == :[] && n.block.nil? && as.none? { |a| a.is_a?(Prism::SplatNode) }
        if as.empty? then @edits[n] = -> { "({})" }
        elsif kh then @edits[n] = -> { "({#{pairs_text(kh.elements)}})" } if as.size == 1 && kh.elements.all?(Prism::AssocNode)
        elsif as.size == 1 && @src.include?("to_ary") then nil
        elsif as.size == 1 then use(n, :hash_of) { "#{PREFIX}hash_of(#{text(as[0])})" }
        elsif as.size.even? then @edits[n] = -> { "({#{as.each_slice(2).map { |k, v| "#{text(k)} => #{text(v)}" }.join(", ")}})" }
        end
      elsif name == :String && n.name == :new && !core_defs.include?(:initialize) && !code.match?(/\bprepend\b/n) && n.block.nil? && kh && as.size <= 2 && options(kh)&.keys == ["capacity"] && options(kh)["capacity"].is_a?(Prism::IntegerNode)
        @edits[n] = -> { as.size == 1 ? "String.new" : "String.new(#{text(as[0])})" }
      elsif name == :Object && n.name == :new && n.block.nil? && as.empty?
        # 名前を見せなければ、空のクラスのオブジェクトと同じ
        return if code.match?(SingletonPass::SHOWN) || code.match?(SingletonPass::NAMED)

        @object = true
        @edits[n] = -> { "Object#{PREFIX}new.new" }
      elsif name == :Integer && n.name == :sqrt && as.size == 1 && kh.nil? && n.block.nil? && !as[0].is_a?(Prism::SplatNode)
        use(n, :isqrt) { "#{PREFIX}isqrt(#{text(as[0])})" }
      elsif name == :Array && n.name == :new && n.block.nil? && kh.nil? && as.size == 2 && as.none? { |a| a.is_a?(Prism::SplatNode) } && !read_only?(as[1]) && !as[1].is_a?(Prism::ConstantReadNode)
        @edits[n] = -> { (t, v = temp, temp) && "(#{t} = (#{text(as[0])}); #{v} = (#{text(as[1])}); Array.new(#{t}, #{v}))" }
      end
    end
  end

  # 1つのオブジェクト・クラスにメソッドを足す def。どれもトップレベルに書いたものだけ。
  #
  #   `def C.f(…)`                     → `class C; def self.f(…); …; end`（ReopenPass が元のクラスにまとめる）
  #   `o = Object.new` と `def o.f(…)` → `class Object__sr_1; end; o = Object__sr_1.new` と `class Object__sr_1; def f(…); …; end`
  #   main の `def self.f(…)`          → `def f(…)`
  class SingletonPass < Pass
    # クラスの名前や、メソッドのありかを見せるもの
    SHOWN = /\b(?:singleton_class|singleton_methods|define_singleton_method|singleton_method|extend|clone|dup|instance_eval|instance_exec|class_eval|ancestors|instance_methods|methods|public_methods|source_location|method_missing|respond_to_missing\?|instance_of\?|prepend|undef_method|remove_method|undef|Marshal|super_method|Ractor|ObjectSpace)(?!\w)|class\s*<<\s*(?!self\b)/n
    NAMED = /\.class\b|\brescue\b|\binspect\b|\bto_s\b|\bmessage\b|===|\bsuperclass\b/n

    private

    def plan
      defs = @nodes.select { |n| n.is_a?(Prism::DefNode) && n.receiver && @parent[@parent[n]].is_a?(Prism::ProgramNode) }
      return if defs.empty? || code.match?(SHOWN)

      defs.group_by { |d| d.receiver.is_a?(Prism::SelfNode) ? :self : d.receiver.respond_to?(:name) ? d.receiver.name : nil }.each do |name, ds|
        case ds[0].receiver
        when Prism::ConstantReadNode then class_defs(name, ds)
        when Prism::LocalVariableReadNode then object_defs(name, ds)
        when Prism::SelfNode then main_defs(ds)
        end
      end
    end

    def inside(d) = render(d.name_loc.start_offset, d.location.end_offset, d.compact_child_nodes - [d.receiver])

    def class_defs(name, ds)
      cs = @nodes.select { |n| (n.is_a?(Prism::ClassNode) || n.is_a?(Prism::ModuleNode)) && n.constant_path.is_a?(Prism::ConstantReadNode) && n.name == name }
      return if cs.empty? || CORE_NAMES.include?(name) || cs.map(&:class).uniq.size != 1 || cs.any? { |c| !@parent[@parent[c]].is_a?(Prism::ProgramNode) || c.location.start_offset > ds[0].location.start_offset }

      # クラスの中の定数は、`def C.f` の本体からは見えない
      inner = cs.flat_map { |c| descendants(c) }.filter_map { |n| n.name if n.is_a?(Prism::ConstantWriteNode) || ((n.is_a?(Prism::ClassNode) || n.is_a?(Prism::ModuleNode)) && !cs.include?(n)) }
      return if ds.any? { |d| descendants(d).any? { |n| (n.is_a?(Prism::ConstantReadNode) && inner.include?(n.name)) || n.class.name.include?("ClassVariable") } }

      word = cs[0].is_a?(Prism::ModuleNode) ? "module" : "class"
      ds.each { |d| @edits[d] = -> { "#{word} #{name}; def self.".b + inside(d) + "; end".b } }
    end

    def object_defs(name, ds)
      writes = @nodes.select { |n| n.respond_to?(:name) && n.name == name && n.class.name.match?(/LocalVariable(?!Read)/) }
      w = writes[0]
      return unless writes.size == 1 && w.is_a?(Prism::LocalVariableWriteNode) && @parent[@parent[w]].is_a?(Prism::ProgramNode) && object_new?(w.value) && !code.match?(NAMED)

      c = "Object#{temp}"
      @edits[w] = -> { "class #{c}; attr_writer :#{PREFIX}w; end; #{name} = #{c}.new" }
      ds.each { |d| @edits[d] = -> { "class #{c}; def ".b + inside(d) + "; end".b } }
    end

    def object_new?(v) = v.is_a?(Prism::CallNode) && v.name == :new && v.receiver.is_a?(Prism::ConstantReadNode) && v.receiver.name == :Object && v.arguments.nil? && v.block.nil?

    # main のメソッドを、受け手なしか self. でだけ、クラスの外から呼ぶとき
    def main_defs(ds)
      ds.group_by(&:name).each do |name, same|
        next if @nodes.any? { |n| n.is_a?(Prism::DefNode) && n.name == name && !same.include?(n) } || BUILTIN[name] || !name.match?(/\A[a-z_]\w*[?!]?\z/)
        next if @nodes.any? { |n| (n.is_a?(Prism::SymbolNode) || n.is_a?(Prism::StringNode)) && n.unescaped == name.to_s }

        calls = @nodes.select { |n| n.is_a?(Prism::CallNode) && n.name == name }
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
    HIDDEN = /\b(?:allocate|define_method|instance_method|class_eval|instance_eval|method_missing|initialize_copy|initialize_dup|Class\.new|superclass|subclasses|freeze|frozen\?|prepend|Marshal|private|protected|method)\b|&:new\b|:new\b|\.\s*class\b|\bself\.new\b/n

    private

    def plan
      classes = @nodes.grep(Prism::ClassNode).group_by(&:name)
      news = @nodes.select { |n| n.is_a?(Prism::CallNode) && n.name == :new }
      return unless news.any? { |n| n.block && n.receiver.is_a?(Prism::ConstantReadNode) && classes.key?(n.receiver.name) }
      return if code.match?(HIDDEN)

      family = families(classes)
      family.uniq(&:__id__).each do |names|
        mine = news.select { |n| n.receiver.is_a?(Prism::ConstantReadNode) && names.include?(n.receiver.name) }
        next unless mine.any?(&:block)
        # 受け手のクラスが文面で決まらない new
        next if news.any? { |n| !n.receiver.is_a?(Prism::ConstantReadNode) } || constants_passed?(names)

        cs = names.flat_map { |c| classes[c] || [] }
        inits = cs.flat_map { |c| (c.body.is_a?(Prism::StatementsNode) ? c.body.body : []).select { |d| d.is_a?(Prism::DefNode) && d.name == :initialize } }
        next unless inits.size == cs.count { |c| descendants(c).any? { |d| d.is_a?(Prism::DefNode) && d.name == :initialize } }
        next unless names.all? { |c| classes[c]&.size == 1 && plain_parent?(classes[c][0], names) }
        next if inits.any? { |d| supers(d).any? && !inherits_init?(owner_class(d), classes, inits) }
        next if mine.any? { |n| heredocs_in?(n) || (n.block && !(n.block.is_a?(Prism::BlockNode) && breaks(n.block.body).empty?)) || !has_init?(classes[n.receiver.name][0], classes, inits) }

        inits.each { |d| @edits[d] = -> { @src.byteslice(d.location.start_offset, d.name_loc.start_offset - d.location.start_offset) + "#{PREFIX}init".b + render(d.name_loc.end_offset, d.location.end_offset, d.compact_child_nodes) } }
        mine.each { |n| @edits[n] = -> { new_text(n) } }
      end
    end

    def new_text(n)
      t = temp
      args = n.arguments ? "(#{text(n.arguments)})" : ""
      "(#{t} = #{n.receiver.name}.new; #{t}.#{PREFIX}init#{args}#{" #{text(n.block)}" if n.block}; #{t})"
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
      @nodes.any? do |n|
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

    # このブロックから抜ける break
    def breaks(n)
      return [] if n.nil?
      return [n] if n.is_a?(Prism::BreakNode) || n.is_a?(Prism::RedoNode)
      return [] if [Prism::BlockNode, Prism::LambdaNode, Prism::DefNode, Prism::WhileNode, Prism::UntilNode].any? { |k| n.is_a?(k) }

      n.compact_child_nodes.flat_map { |x| breaks(x) }
    end
  end
end
