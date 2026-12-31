# frozen_string_literal: true

require_relative "source_rewrite_procs"
require_relative "source_rewrite_class_values"

module SourceRewrite
  # ほかの段が読めない、ブロックの受け渡し（docs/decisions/2026-12-27-block-forms.md）。ブロックをグローバル変数で渡し、受け取るメソッドの
  # 最初の文で受け取る。
  #
  #   k.new(1, &b)                       → (t = k; $__sr_handed = b; begin; t.new(1); ensure; $__sr_handed = nil; end)
  #   def initialize(n, &h) = (@h = h)   → def initialize(n); h = $__sr_handed; $__sr_handed = nil; (@h = h); end
  #
  # 引数に計算があれば、変数は最後の引数を計算した後に入れる。同じ名前のメソッドは、どれもはじめに変数を空にするので、中で呼ぶメソッドには渡らない。
  #
  # 書き換えるのは次の2つ。
  # - InitPass と DynamicNewPass が読めない、`new` に渡すブロックと initialize
  # - モジュールのメソッドとクラスの関数の `&b` と、ブロックを使うメソッドへの `super`。組み込みのメソッドと違う名前のものだけ
  class HandedBlockPass < Pass
    include Prelude
    include Scopes
    include ClassTest

    SLOT = "$#{PREFIX}handed"
    # ブロックの行き先を、ほかのところから変えたり見たりするもの。`require` したクラスのメソッドは、変数を見ない
    HIDDEN = /\b(?:require|require_relative|BasicObject|global_variables|Ractor|TracePoint|set_trace_func|binding|method_missing|Thread|Fiber)\b|(?:def (?:\w+\.)?|:|alias )block_given\?/n
    # initialize の動き方を、ほかのところから変えたり見たりするもの
    HIDDEN_NEW = /\b(?:prepend|initialize_copy|initialize_dup|Marshal)\b|\bdef (?:\w+\.)?new\b|&:new\b|\b(?:send|__send__|public_send|method|public_method)[( ]\s*:new\b|:initialize\b|["']initialize["']/n
    # `new` がブロックを使う組み込みのクラス
    TAKERS = %i[Array Hash Proc Class Module Struct Data Enumerator Set Thread Fiber].freeze
    # メソッドの名前の Symbol を渡しても、ブロックの受け渡しが変わらないもの
    NAMED = %i[private public protected private_class_method public_class_method module_function respond_to? method_defined? instance_methods].freeze

    private

    def plan
      return if code.match?(HIDDEN) || helpers_redefined?

      calls = plain_classes? ? new_calls : []
      picked = pick_methods(calls.empty? ? [] : [:initialize])
      hand(@nodes.grep(Prism::DefNode).select { |d| d.name == :initialize }, calls) unless calls.empty? || stuck?(calls, [:initialize, *picked.keys])
      # 中で同じ名前のメソッドを呼び合うと、書き換えの組が重なるので、1つずつ決める
      picked.each { |name, ds| hand(ds, calls_of(name)) }
      add_check
    end

    # `new` にブロックを渡す呼び出しのうち、ほかの段が読めないもの
    def new_calls
      return [] if code.match?(HIDDEN_NEW)

      @nodes.grep(Prism::CallNode).select { |n| n.name == :new && n.block && !(n.receiver.is_a?(Prism::ConstantReadNode) && CORE_NAMES.include?(n.receiver.name)) && !n.receiver.is_a?(Prism::ConstantPathNode) }
    end

    def calls_of(name) = @nodes.grep(Prism::CallNode).select { |n| n.name == name && n.block }

    # 書き換えるメソッドの名前と、その def。others は、ほかに書き換えるメソッドの名前
    def pick_methods(others)
      defs = @nodes.grep(Prism::DefNode).group_by(&:name)
      open = defs.reject { |name, _| %i[initialize new].include?(name) || BUILTIN[name] || CoreMethods::OBJECT.include?(name.to_s) || !name.match?(/\A[a-z_]\w*[?!]?\z/) || named?(name) }
      picked = open.select { |_, ds| ds.any? { |d| needed?(d, ds) } }
      # ここで変数を使って渡すブロックは Proc になるので、その中で yield するメソッドも書き換える
      loop do
        added = open.reject { |name, ds| picked.key?(name) || ds.none? { |d| yields(d).any? { |n| in_proc?(n, d, picked) } } }
        break if added.empty?

        picked.merge!(added)
      end
      loop do
        wrong = picked.select { |name, ds| !handable?(ds, calls_of(name)) || stuck?(calls_of(name), [*others, *picked.keys]) }
        break if wrong.empty?

        picked = picked.except(*wrong.keys)
      end
      picked
    end

    # 渡すブロックの中で、書き換えないメソッドのブロックを `yield` するか。Proc の中の `yield` は読めない
    def stuck?(calls, names)
      calls.any? do |c|
        c.block.is_a?(Prism::BlockNode) && descendants(c.block).any? do |n|
          (n.is_a?(Prism::YieldNode) || (n.is_a?(Prism::CallNode) && n.name == :block_given? && n.receiver.nil?)) && !names.include?(enclosing(n, Prism::DefNode)&.name)
        end
      end
    end

    # d が受け取ったブロックを使う `yield` と `block_given?`
    def yields(d) = own(d, Prism::YieldNode, Prism::CallNode).select { |n| n.is_a?(Prism::YieldNode) || (n.name == :block_given? && n.receiver.nil?) }

    # d の中の n が、Proc になるブロックの中にあるか
    def in_proc?(n, d, picked)
      until n.equal?(d)
        return true if n.is_a?(Prism::LambdaNode)

        up = @parent[n]
        return true if n.is_a?(Prism::BlockNode) && (proc_maker?(up) || (up.is_a?(Prism::CallNode) && (picked.key?(up.name) || @nodes.grep(Prism::DefNode).any? { |x| x.name == up.name && x.parameters&.block })))

        n = up
      end
      false
    end

    # harness/ast.rb が断る形か
    def needed?(d, ds)
      ps = d.parameters
      return true if ps&.block && (singleton_def?(d) || enclosing(d, Prism::ClassNode, Prism::ModuleNode).is_a?(Prism::ModuleNode))

      return true if yields(d).any? { |n| in_proc?(n, d, {}) }

      !own(d, Prism::SuperNode, Prism::ForwardingSuperNode).empty? && ds.any? { |x| x.parameters&.block || !own(x, Prism::YieldNode).empty? }
    end

    # メソッドの名前を、Symbol や文字列、alias で使うか
    def named?(name)
      @naming ||= begin
        as, names = @nodes.of(Prism::SymbolNode, Prism::StringNode, Prism::AliasMethodNode).partition { _1.is_a?(Prism::AliasMethodNode) }
        olds = as.flat_map { [_1.old_name, _1.new_name] }
        names = names.reject do |s|
          up = @parent[s]
          call = up.is_a?(Prism::ArgumentsNode) ? @parent[up] : nil
          (call.is_a?(Prism::CallNode) && NAMED.include?(call.name)) || up.is_a?(Prism::AssocNode)
        end
        { any: !olds.all?(Prism::SymbolNode), names: Names.new((names + olds.grep(Prism::SymbolNode)).map { _1.unescaped.b }) }
      end
      @naming[:any] || @naming[:names].include?(name.to_s.b)
    end

    # d の本体に直接書いた kinds
    def own(d, *kinds) = descendants(d).select { |n| kinds.any? { n.is_a?(_1) } && enclosing(n, Prism::DefNode).equal?(d) }

    # defs のどれかに届く calls のブロックを、変数で渡す
    def handable?(defs, calls) = defs.all? { |d| slot_def?(d) } && calls.all? { |n| passable?(n) }

    def hand(defs, calls)
      return unless handable?(defs, calls)

      kept = @edits.dup
      begin
        defs.each { |d| receive(d) }
        calls.each { |n| @edits[n] = -> { call_text(n) } }
      rescue GiveUp
        @edits.replace(kept)
      end
    end

    # 組み込みの initialize がブロックを使うクラスを継承したものがないか
    def plain_classes?
      @nodes.grep(Prism::ClassNode).all? do |c|
        up = c.superclass
        up.nil? || (up.is_a?(Prism::ConstantReadNode) && !(CORE_NAMES - CORE_ERRORS - %i[Object]).include?(up.name))
      end && @nodes.grep(Prism::ClassNode).none? { |c| c.constant_path.is_a?(Prism::ConstantReadNode) && CORE_NAMES.include?(c.name) && !stand_in?(c) && descendants(c).any? { |d| d.is_a?(Prism::DefNode) && d.name == :initialize } }
    end

    def slot_def?(d)
      ps = d.parameters
      (d.receiver.nil? || d.receiver.is_a?(Prism::SelfNode)) && !heredocs_in?(d) && (ps.nil? || (ps.optionals + ps.keywords.grep(Prism::OptionalKeywordParameterNode)).all? { |o| calm?(o.value) }) &&
        !ps&.keyword_rest.is_a?(Prism::ForwardingParameterNode) && (ps&.block.nil? || ps.block.name)
    end

    # 既定値の計算が、`new`・Proc・このファイルのメソッドを呼ばないか（呼ぶと、変数を空にする前にほかの受け手が動きうる）。
    # 渡されたブロックがあるかも、本体で受け取るまでわからない
    def calm?(v)
      descendants(v).all? do |n|
        next !method_names.include?(n.name) && !%i[new send __send__ public_send call instance_eval instance_exec block_given? [] === then tap].include?(n.name) if n.is_a?(Prism::CallNode)

        [Prism::YieldNode, Prism::BlockNode, Prism::LambdaNode, Prism::BlockArgumentNode, Prism::SuperNode, Prism::ForwardingSuperNode, Prism::EmbeddedStatementsNode].none? { n.is_a?(_1) }
      end
    end

    def passable?(n)
      return false if n.safe_navigation? || heredocs_in?(n)
      return false if n.arguments&.arguments&.any? { |a| a.is_a?(Prism::ForwardingArgumentsNode) || (a.is_a?(Prism::KeywordHashNode) && a.elements.any? { |e| e.is_a?(Prism::AssocNode) && e.value.is_a?(Prism::ImplicitNode) }) }

      n.block.is_a?(Prism::BlockArgumentNode) ? !n.block.expression.nil? && !n.block.expression.is_a?(Prism::SymbolNode) : !jumps?(n.block.body, Prism::BreakNode, Prism::RedoNode)
    end

    # 受け取った変数を空にしてから、本体を動かす
    def receive(d)
      b = d.parameters&.block
      uses = yields(d)
      supers = own(d, Prism::SuperNode, Prism::ForwardingSuperNode)
      raise GiveUp if supers.any? { |n| (n.is_a?(Prism::SuperNode) && n.arguments&.arguments || []).any?(Prism::ForwardingArgumentsNode) || heredocs_in?(n) || !calm_block?(n.block) || n.block.is_a?(Prism::BlockNode) && jumps?(n.block.body, Prism::BreakNode, Prism::RedoNode) }

      kept = uses.empty? && supers.empty? ? nil : temp
      uses.each { |n| @edits[n] = -> { n.is_a?(Prism::YieldNode) ? yield_text(n, kept) : "(!#{kept}.nil?)" } }
      supers.each { |n| @edits[n] = -> { super_text(n, kept) } }
      pre = [kept && "#{kept} = #{SLOT}", b && "#{b.name} = #{kept || SLOT}", "#{SLOT} = nil"].compact
      @edits[b] = -> { "" } if b
      @edits[d] = -> { def_text(d, b, pre) }
    end

    def def_text(d, b, pre)
      ps = d.parameters
      list = ps ? (ps.requireds + ps.optionals + [ps.rest] + ps.posts + ps.keywords + [ps.keyword_rest]).compact.sort_by { _1.location.start_offset }.map { text(_1) } : []
      return rebuilt_def(d, list, pre) if ps

      head = @src.byteslice(d.location.start_offset, d.name_loc.end_offset - d.location.start_offset)
      return head + "(); #{pre.join("; ")}; end".b if d.body.nil?

      body = render(d.body.location.start_offset, d.body.location.end_offset, [d.body])
      return head + "() = (#{pre.join("; ")}; ".b + body + ")".b if d.equal_loc

      tail = render(d.name_loc.end_offset, d.location.end_offset, [d.body]).sub(/\A\s*\(\s*\)/n, "")
      d.body.is_a?(Prism::BeginNode) && d.body.begin_keyword_loc.nil? ? head + "; #{pre.join("; ")}; begin; ".b + tail + "; end".b : head + "; #{pre.join("; ")}; ".b + tail
    end

    # `super` は、受け取ったブロックも渡す
    def super_text(n, kept)
      block = n.block
      handed = block ? block_value(block) || kept : kept
      set = "#{SLOT} = #{handed}"
      as = n.is_a?(Prism::SuperNode) && n.arguments ? n.arguments.arguments : []
      # 引数の計算が呼ぶメソッドが変数を空にするので、最後の引数の後に入れる
      return "(begin; super(#{[*as[0..-2].map { text(_1) }, last_text(as.last, set)].join(", ")}); ensure; #{SLOT} = nil; end)" unless as.all? { |a| read_only?(a) }

      call = n.is_a?(Prism::ForwardingSuperNode) ? "super" : "super(#{as.map { text(_1) }.join(", ")})"
      "(#{set}; begin; #{call}; ensure; #{SLOT} = nil; end)"
    end

    # `&x` の x が、文面から Proc か nil とわかるか
    def sure?(b)
      e = b.expression
      return true if e.nil? || proc_maker?(e) || e.is_a?(Prism::LambdaNode) || e.is_a?(Prism::NilNode)

      # 受け取ったブロックの変数。代入し直していれば、Symbol なども入りうる
      e.is_a?(Prism::LocalVariableReadNode) && enclosing(b, Prism::DefNode) && bindings(e)&.all? { |x| x.is_a?(Prism::BlockParameterNode) && @parent[@parent[x]].is_a?(Prism::DefNode) }
    end

    # ブロックの値を先に計算しても、引数の値が変わらないか
    def calm_block?(b) = !b.is_a?(Prism::BlockArgumentNode) || b.expression.nil? || proc_maker?(b.expression) || b.expression.is_a?(Prism::LambdaNode) || read_only?(b.expression)

    # 渡すブロックの値。`&` だけなら nil
    def block_value(b)
      return "proc #{text(b)}" if b.is_a?(Prism::BlockNode)
      return if b.expression.nil?

      sure?(b) ? "(#{text(b.expression)})" : "#{PREFIX}handed_block(#{text(b.expression)})"
    end

    # 文面から Proc とわからない `&x` があれば、動かすときに確かめる関数を足す
    def add_check
      return if code.include?("def #{PREFIX}handed_block(") || @edits.keys.none? { |n| [Prism::CallNode, Prism::SuperNode, Prism::ForwardingSuperNode].any? { n.is_a?(_1) } && n.block.is_a?(Prism::BlockArgumentNode) && !sure?(n.block) }

      prepend_definitions { "def #{PREFIX}handed_block(b) = b.nil? || b.is_a?(Proc) ? b : b.is_a?(Method) ? b.to_proc : #{PREFIX}out_of_model(\"a block argument that is not a Proc\");" }
    end

    def call_text(n)
      as = n.arguments&.arguments || []
      k = n.receiver.nil? || n.receiver.is_a?(Prism::SelfNode) ? "self" : own_class_name?(n.receiver) ? text(n.receiver) : temp
      set = "#{SLOT} = #{block_value(n.block)}"
      still = as.empty? || calm_block?(n.block) && as.all? { |a| read_only?(a) }
      list = still ? as.map { text(_1) } : [*as[0..-2].map { text(_1) }, last_text(as.last, set)]
      made = "begin; #{n.receiver.nil? ? "" : "#{k}."}#{n.name}#{"(#{list.join(", ")})" unless list.empty? && n.receiver}; ensure; #{SLOT} = nil; end"
      made = "(#{set}; #{made})" if still
      return made.start_with?("(") ? made : "(#{made})" unless k.start_with?(PREFIX)

      return "(#{k} = (#{text(n.receiver)}); #{made})" unless n.name == :new

      seen = TAKERS.select { |c| c == :Array || c == :Hash || @nodes.grep(Prism::ConstantReadNode).any? { |x| x.name == c } }
      "(#{k} = (#{text(n.receiver)}); #{seen.map { |c| same(k, c) }.join(" || ")} ? #{PREFIX}out_of_model(\"new with a block on a built-in class\") : #{made})"
    end

    # 組み込みのクラスを指さない定数か。`H = Hash` のように代入した定数は、組み込みのクラスかもしれない
    def own_class_name?(r)
      return false unless [Prism::ConstantReadNode, Prism::ConstantPathNode].any? { r.is_a?(_1) }

      @given_constants ||= @nodes.select { |n| n.class.name.match?(/Constant(?:Path)?(?:\w*Write|Target)Node\z/) }.to_set { |n| (n.respond_to?(:target) ? n.target : n).name }
      !@given_constants.include?(r.name)
    end

    # 最後の引数を計算した後に、set を動かす
    def last_text(a, set)
      t = temp
      case a
      when Prism::SplatNode then "*(#{t} = [#{text(a)}]; #{set}; #{t})"
      when Prism::KeywordHashNode
        e = a.elements.last
        front = a.elements[0..-2].map { text(_1) }
        value = "(#{t} = (#{text(e.value)}); #{set}; #{t})"
        [*front, e.is_a?(Prism::AssocSplatNode) ? "**#{value}" : e.operator_loc ? "#{text(e.key)} => #{value}" : "#{text(e.key)} #{value}"].join(", ")
      else "(#{t} = (#{text(a)}); #{set}; #{t})"
      end
    end
  end

  # ブロックを受け取る proc・lambda・ブロック `|v, &b|` と、Proc の `f.call(x) { … }`。上と同じ変数で渡す。
  # `&b` のない Proc も、はじめに変数を空にする。`yield` はブロックを渡さないので、b は nil になる
  class ProcBlockPass < HandedBlockPass
    # Proc の受け取り方を、文面と違う形で見たり、呼んだりするもの
    # （`b.to_proc` は、下の add_check と library_sources/block_calls.rb の Method の値の変換。Method があれば `method` で止まる）
    HIDDEN_PROC = /(?<!return b\.)(?<!Method\) \? b\.)\bto_proc\b|\b(?:parameters|define_method|define_singleton_method|method|instance_method|public_method|ruby2_keywords|local_variables)\b|&:|===/n
    CALLS = %i[call yield []].freeze

    private

    def plan
      @literals = @nodes.of(Prism::BlockNode, Prism::LambdaNode)
      taking = @literals.select { |n| block_of(n) }
      return if taking.empty? || code.match?(HIDDEN) || code.match?(HIDDEN_PROC) || helpers_redefined? || CALLS.any? { method_names.include?(_1) }

      calls = @nodes.grep(Prism::CallNode).select { |n| CALLS.include?(n.name) && n.block && n.receiver }
      values = calls.empty? ? [] : @literals.select { |n| value?(n) }
      return unless calls.all? { |n| passable?(n) } && !stuck?(calls, []) && (taking + values).all? { |n| plain?(n) }

      taking.each { |n| @edits[n] = -> { literal_text(n, list_of(n), ["#{block_of(n).name} = #{SLOT}", "#{SLOT} = nil"]) } }
      values.each { |n| @edits[n] ||= -> { literal_text(n, list_of(n), ["#{SLOT} = nil"]) } }
      calls.each { |n| @edits[n] = -> { call_text(n) } }
      add_check
    end

    def shape(n) = n.parameters.is_a?(Prism::BlockParametersNode) ? n.parameters : nil

    def block_of(n)
      b = shape(n)&.parameters&.block
      b if b.is_a?(Prism::BlockParameterNode) && b.name
    end

    # 引数がどれも必須で、本体の前に文を足せるか
    def plain?(n)
      return n.parameters.nil? unless shape(n)

      ps = shape(n).parameters
      shape(n).locals.empty? && !heredocs_in?(n) && !jumps?(n.body, Prism::RedoNode) && (ps.nil? || (ps.compact_child_nodes - [ps.block]).all?(Prism::RequiredParameterNode))
    end

    # ブロックでなく、値として呼ばれうるか
    def value?(n)
      up = @parent[n]
      n.is_a?(Prism::LambdaNode) || proc_maker?(up) || (up.is_a?(Prism::CallNode) && (method_names.include?(up.name) || (up.name == :new && !(up.receiver.is_a?(Prism::ConstantReadNode) && CORE_NAMES.include?(up.receiver.name)))))
    end

    def list_of(n) = (shape(n)&.parameters&.requireds || []).map { text(_1) }
  end
end
