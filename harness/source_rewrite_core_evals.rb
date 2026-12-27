# frozen_string_literal: true

require_relative "source_rewrite_literal_sends"

module SourceRewrite
  # `Array`・`Hash`・`String` を継承したクラスのあるファイルの、`x.instance_eval { … }` と `x.instance_exec(a) { |v| … }`
  # （docs/decisions/2026-12-27-core-inheritance.md）。CorePass は self が変わるブロックを扱わないので、先に受け手を書いた式にする。
  #
  #   a.instance_eval { size + self[0] }     (t = (a); t.size + t[0])
  #   a.instance_exec(1) { |n| first + n }   (t = (a); proc { |n| t.first + n }.call(1))
  #
  # 受け手を書くと private のメソッドは呼べず、インスタンス変数は別のものになるので、そういうファイルやブロックは元のまま残す。
  class CoreEvalPass < Pass
    include CoreChildren

    EVALS = %i[instance_eval instance_exec].freeze
    # 動いているところを見る関数
    SCOPED = %i[binding eval local_variables __method__ __callee__ caller caller_locations].freeze

    private

    def plan
      calls = @nodes.grep(Prism::CallNode).select { |n| EVALS.include?(n.name) }
      return if calls.empty? || !core_children?
      raise GiveUp if code.match?(/\b(?:private|protected|module_function|method_missing|undef|undef_method|remove_method|prepend|BasicObject)\b/n) || method_names.intersect?(EVALS)

      calls.each { |n| written(n) }
    end

    def written(n)
      b = n.block
      raise GiveUp unless n.receiver && !n.safe_navigation? && b.is_a?(Prism::BlockNode) && (b.body.nil? || b.body.is_a?(Prism::StatementsNode)) && !heredocs_in?(n)

      as = n.arguments&.arguments || []
      raise GiveUp if n.name == :instance_eval && as.any? || as.any? { |a| a.is_a?(Prism::KeywordHashNode) || a.is_a?(Prism::ForwardingArgumentsNode) }

      t = temp
      inside = b.body ? descendants(b.body) : []
      inside.each { |x| own(x, t) }
      # ブロックの中だけの変数は、外に出さない
      return @edits[n] = -> { "(#{t} = (#{text(n.receiver)}); #{b.body ? render(b.opening_loc.end_offset, b.closing_loc.start_offset, [b.body]) : "nil"})".b } if b.parameters.nil? && inside.none? { |x| x.class.name.match?(/LocalVariable\w*(?:Write|Target)Node\z/) }

      given = n.name == :instance_eval ? t : as.map { text(_1) }.join(", ")
      @edits[n] = -> { "(#{t} = (#{text(n.receiver)}); proc #{text(b)}.call(#{given}))".b }
    end

    def own(x, t)
      case x
      when Prism::SelfNode then @edits[x] = -> { t }
      when Prism::DefNode, Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode, Prism::SuperNode, Prism::ForwardingSuperNode, Prism::BreakNode, Prism::DefinedNode, Prism::AliasMethodNode, Prism::NextNode then raise GiveUp
      when Prism::CallNode
        raise GiveUp if EVALS.include?(x.name)
        return if x.receiver
        raise GiveUp if SCOPED.include?(x.name)

        tops = @nodes.grep(Prism::DefNode).any? { |d| d.name == x.name && d.receiver.nil? && enclosing(d, Prism::ClassNode, Prism::ModuleNode).nil? }
        if tops || Object.private_method_defined?(x.name)
          raise GiveUp if @nodes.of(Prism::DefNode, Prism::SymbolNode).any? { |d| d.is_a?(Prism::DefNode) ? d.name == x.name && enclosing(d, Prism::ClassNode, Prism::ModuleNode) : d.unescaped == x.name.to_s }

          return
        end
        # どこにもない名前は、受け手を書くと例外が変わる
        raise GiveUp unless method_names.include?(x.name) || [Array, Hash, String].any? { |k| k.method_defined?(x.name) }

        # 引数のない名前が受け手になければ NameError。受け手を書くと NoMethodError になる
        raise GiveUp if x.variable_call? && !everywhere?(x.name)

        @edits[x] = -> { "#{t}.#{inner(x)}".b }
      else raise GiveUp if x.class.name.include?("InstanceVariable") || x.class.name.include?("ClassVariable")
      end
    end

    # 継承したクラスの値なら、必ず name を持つか
    def everywhere?(name)
      @nodes.grep(Prism::ClassNode).all? do |c|
        next true unless core_child?(c) && CORE.key?(c.superclass.name)

        CORE[c.superclass.name].method_defined?(name) || c.body.is_a?(Prism::StatementsNode) && c.body.body.any? { |d| d.is_a?(Prism::DefNode) && d.receiver.nil? && d.name == name }
      end
    end

    CORE = { Array:, Hash:, String: }.freeze
  end
end
