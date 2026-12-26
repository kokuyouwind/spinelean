# frozen_string_literal: true

require_relative "source_rewrite_dispatch"

module SourceRewrite
  # ブロックを渡す定数の呼び出しのうち、後の段が読む形にできるもの（docs/decisions/2026-12-25-constant-blocks.md）。
  #
  #   Kernel.lambda { 1 }                  lambda { 1 }
  #   base = Base; Class.new(base) { … }   base = Base; Class.new(Base) { … }
  #   Class.new(a.first) { … }; 1          nil; 1                                 （できたクラスを使わず、親がクラスのとき）
  #
  # 変数の値は、同じ並びの前の文で1度だけ定数を入れたものと、どの呼び出しも同じ定数を渡す引数だけを見る。
  class ConstantBlockPass < Pass
    include Prelude

    # 作ったクラスを数えたり、作ったときに動いたりするもの
    WATCHED = /\b(?:inherited|ObjectSpace|subclasses|method_added|singleton_method_added|const_missing|eval|binding|instance_eval|instance_exec|class_eval|class_exec|module_eval|send|__send__|public_send|define_method|method)\b/n

    private

    def plan
      calls = @nodes.grep(Prism::CallNode).select { |n| n.block.is_a?(Prism::BlockNode) && n.receiver }
      calls.each { |n| kernel(n) }
      return if helpers_redefined? || code.match?(WATCHED)

      calls.each { |n| class_new(n) if n.name == :new && n.receiver.is_a?(Prism::ConstantReadNode) && n.receiver.name == :Class && n.arguments&.arguments&.size == 1 }
    end

    # `Kernel.proc { … }`。名前は CRuby でも組み込みの関数を指す
    def kernel(n)
      return unless %i[proc lambda].include?(n.name) && n.arguments.nil? && !n.safe_navigation? && %w[Kernel ::Kernel].include?(n.receiver.slice)
      return if @nodes.of(Prism::DefNode, Prism::SymbolNode, Prism::AliasMethodNode, Prism::ModuleNode).any? { |x| defines?(x, n.name) || x.is_a?(Prism::ModuleNode) && x.name == :Kernel && enclosing(x, Prism::ClassNode, Prism::ModuleNode) }

      # BasicObject を継承するクラスの中では、受け手のない proc は Kernel に届かない
      return if (c = enclosing(n, Prism::ClassNode)) && blank_classes.include?(c.name)

      @edits[n] = -> { "#{n.name} #{text(n.block)}" }
    end

    # BasicObject から Object を通らずに継承するクラスの名前。上のクラスが別のクラスでも、開き直した本体でもよい
    def blank_classes
      @blank_classes ||= begin
        ups = @nodes.grep(Prism::ClassNode).select { |x| x.superclass.respond_to?(:name) }.map { |x| [x.name, x.superclass.name] }
        found = [:BasicObject]
        nil while (more = ups.filter_map { |k, up| k if found.include?(up) } - found).any? && found.concat(more)
        found
      end
    end

    def defines?(x, name)
      (x.is_a?(Prism::DefNode) && x.name == name) || (x.is_a?(Prism::SymbolNode) && x.unescaped == name.to_s) || (x.is_a?(Prism::AliasMethodNode) && x.new_name.slice.delete_prefix(":") == name.to_s)
    end

    def class_new(n)
      up = n.arguments.arguments[0]
      if up.is_a?(Prism::LocalVariableReadNode) && (c = constant_of(up))
        @edits[up] = -> { c == "Object" ? "" : c }
      elsif unused?(n) && only_defs?(n.block) && !heredocs_in?(n) && (up.is_a?(Prism::LocalVariableReadNode) ? constant_of(up) : first_given(up))
        @edits[n] = -> { "nil#{"\n" * n.slice.b.count("\n")}" }
      end
    end

    def unused?(n) = (up = @parent[n]).is_a?(Prism::StatementsNode) && !up.body.last.equal?(n)

    def only_defs?(b) = b.parameters.nil? && (b.body.nil? || b.body.is_a?(Prism::StatementsNode) && b.body.body.all? { |d| d.is_a?(Prism::DefNode) && d.receiver.nil? })

    # 変数 v に入っている定数の名前。決まらなければ nil
    def constant_of(v)
      scope = scope_of(v)
      same = @nodes.select { |x| x.respond_to?(:name) && x.name == v.name && x.class.name.match?(/LocalVariable\w*(?:Write|Target)|Parameter/) && scope_of(x).equal?(scope) }
      return nil unless same.size == 1

      value = same[0].is_a?(Prism::LocalVariableWriteNode) ? (same[0].value if before?(same[0], v)) : given(same[0], scope)
      value.name.to_s if value.is_a?(Prism::ConstantReadNode) && fixed?(value)
    end

    def scope_of(n) = enclosing(n, Prism::DefNode, Prism::BlockNode, Prism::LambdaNode, Prism::ClassNode, Prism::ModuleNode, Prism::ProgramNode)

    # w が、v を含む文と同じ並びの前にある文か
    def before?(w, v)
      list = @parent[w]
      return false unless list.is_a?(Prism::StatementsNode)

      v = @parent[v] until v.nil? || @parent[v].equal?(list)
      !v.nil? && list.body.index { _1.equal?(w) } < list.body.index { _1.equal?(v) }
    end

    # 書き直されない、トップレベルのクラスか組み込みのクラスの名前
    def fixed?(c)
      made = @nodes.select { |x| x.respond_to?(:name) && x.name == c.name && x.class.name.match?(/Constant\w*(?:Write|Target)|ClassNode|ModuleNode/) }
      return Object.const_defined?(c.name) && Object.const_get(c.name).is_a?(Class) if made.empty?

      made.all? { |x| x.is_a?(Prism::ClassNode) && @parent[@parent[x]].is_a?(Prism::ProgramNode) }
    end

    # 引数 p に、どの呼び出しも同じ定数を渡すなら、その定数
    def given(p, scope)
      return nil unless p.is_a?(Prism::RequiredParameterNode)

      sites = scope.is_a?(Prism::DefNode) ? def_sites(scope) : scope.is_a?(Prism::LambdaNode) ? lambda_sites(scope) : nil
      list = (scope.is_a?(Prism::LambdaNode) ? scope.parameters&.parameters : scope.parameters)
      return nil if sites.nil? || sites.empty? || list.nil? || list.compact_child_nodes.size != list.requireds.size

      i = list.requireds.index { _1.equal?(p) }
      values = sites.map { |c| as = c.arguments&.arguments || []; as[i] if as.size == list.requireds.size }
      values[0] if values.all? { |x| x.is_a?(Prism::ConstantReadNode) && x.name == values[0].name && enclosing(x, Prism::ClassNode, Prism::ModuleNode).nil? }
    end

    # `def f(*a) = a.first` の `a.first` に、どの呼び出しも変わらないクラスの定数を渡すか
    def first_given(e)
      return false unless e.is_a?(Prism::CallNode) && e.name == :first && e.arguments.nil? && e.block.nil? && !e.safe_navigation? && e.receiver.is_a?(Prism::LocalVariableReadNode)

      d = scope_of(e)
      ps = d.parameters if d.is_a?(Prism::DefNode)
      return false unless ps && ps.compact_child_nodes.size == ps.requireds.size + 1 && ps.rest.is_a?(Prism::RestParameterNode) && ps.rest.name == e.receiver.name && untouched?(e, d)

      sites = def_sites(d, anywhere: true)
      !sites.nil? && !sites.empty? && sites.all? { |c| (as = c.arguments&.arguments || []).none?(Prism::SplatNode) && (x = as[ps.requireds.size]).is_a?(Prism::ConstantReadNode) && fixed?(x) && !%i[Class].include?(x.name) }
    end

    # e の前で、変数を書き換えも、中身を変えもしないか
    def untouched?(e, d) = descendants(d).select { |x| x.respond_to?(:name) && x.name == e.receiver.name && x.class.name.include?("LocalVariable") && x.location.start_offset < e.location.start_offset }.empty?

    # トップレベルの def の呼び出し
    def def_sites(d, anywhere: false)
      return nil unless d.receiver.nil? && (anywhere ? !BUILTIN[d.name] : @parent[@parent[d]].is_a?(Prism::ProgramNode)) && @nodes.of(Prism::DefNode, Prism::SymbolNode, Prism::AliasMethodNode).none? { |x| !x.equal?(d) && defines?(x, d.name) }

      sites = @nodes.grep(Prism::CallNode).select { |c| c.name == d.name }
      sites if anywhere || sites.all? { |c| c.receiver.nil? }
    end

    # `F = ->(k) { … }` と `f = ->(k) { … }` を `.call` で呼ぶもの
    def lambda_sites(l)
      w = @parent[l]
      return nil unless w.is_a?(Prism::ConstantWriteNode) || w.is_a?(Prism::LocalVariableWriteNode)

      names = @nodes.select { |x| x.respond_to?(:name) && x.name == w.name && !x.equal?(w) && x.class.name.match?(/Constant|LocalVariable|Parameter|ClassNode|ModuleNode/) }
      sites = names.map { @parent[_1] }
      sites if names.all? { |x| x.is_a?(Prism::ConstantReadNode) || x.is_a?(Prism::LocalVariableReadNode) } && sites.each_with_index.all? { |c, i| c.is_a?(Prism::CallNode) && c.name == :call && c.receiver.equal?(names[i]) && c.block.nil? }
    end
  end
end
