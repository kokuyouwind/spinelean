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

    # 渡されたブロックを、呼ばれているあいだだけ使う組み込み
    BLOCK_TAKERS = %i[each each_with_index each_with_object each_pair each_value each_key each_char map collect flat_map select filter reject find detect any? all? none? sum count inject reduce times
                      map! select! reject! upto downto step sort_by min_by max_by group_by partition fetch tap then loop to_h transform_values].freeze

    private

    def plan
      calls = @nodes.grep(Prism::CallNode).select { |n| EVALS.include?(n.name) }
      return if calls.empty? || !core_children?
      raise GiveUp if code.match?(/\b(?:private|protected|module_function|method_missing|undef|undef_method|remove_method|prepend|BasicObject)\b/n) || method_names.intersect?([*EVALS, :proc, :call, :is_a?])

      calls.each { |n| written(n) }
    end

    def written(n)
      b = n.block
      raise GiveUp unless n.receiver && !n.safe_navigation? && b.is_a?(Prism::BlockNode) && (b.body.nil? || b.body.is_a?(Prism::StatementsNode)) && !heredocs_in?(n)

      as = n.arguments&.arguments || []
      raise GiveUp if n.name == :instance_eval && as.any? || as.any? { |a| a.is_a?(Prism::KeywordHashNode) || a.is_a?(Prism::ForwardingArgumentsNode) }

      t = temp
      # 引数の既定値の中の self は、書き直さない
      raise GiveUp if b.parameters && descendants(b.parameters).any? { |x| x.class.name.match?(/Optional\w*ParameterNode\z/) }

      inside = b.body ? descendants(b.body) : []
      # 後で呼ぶ手続きは、次に来たときの受け手を見てしまう
      raise GiveUp if inside.any? { |x| x.is_a?(Prism::LambdaNode) || x.is_a?(Prism::BlockNode) && (!BLOCK_TAKERS.include?(@parent[x].name) || method_names.include?(@parent[x].name) || code.match?(/\blazy\b/n)) || x.is_a?(Prism::BlockArgumentNode) && !x.expression.is_a?(Prism::SymbolNode) }

      sure = child_class(n.receiver)
      inside.each { |x| own(x, t, sure) }
      # ブロックの中だけの変数は、外に出さない
      return @edits[n] = -> { "(#{t} = (#{text(n.receiver)}); #{b.body ? render(b.opening_loc.end_offset, b.closing_loc.start_offset, [b.body]) : "nil"})".b } if b.parameters.nil? && as.empty? && inside.none? { |x| x.class.name.match?(/LocalVariable\w*(?:Write|Target)Node\z/) }

      given = n.name == :instance_eval ? t : as.map { text(_1) }.join(", ")
      @edits[n] = -> { "(#{t} = (#{text(n.receiver)}); proc #{text(b)}.call(#{given}))".b }
    end

    # d の中で、self か、self に呼ぶ自作のメソッドを使うか
    def self_read?(d)
      descendants(d).any? { |x| x.is_a?(Prism::SelfNode) || x.class.name.match?(/InstanceVariable|Super/) || x.is_a?(Prism::CallNode) && x.receiver.nil? && !(Object.private_method_defined?(x.name) && !method_names.include?(x.name) && !SCOPED.include?(x.name)) }
    end

    # 文面から決まる、継承したクラスの名前
    def child_class(r)
      case r
      when Prism::CallNode then r.receiver.name if r.name == :new && r.receiver.is_a?(Prism::ConstantReadNode) && @nodes.grep(Prism::ClassNode).any? { |c| c.name == r.receiver.name && core_child?(c) } && @nodes.grep(Prism::DefNode).none? { |d| d.name == :new }
      when Prism::LocalVariableReadNode
        given = @nodes.select { |x| x.respond_to?(:name) && x.name == r.name && x.class.name.match?(/LocalVariable\w*(?:Write|Target)Node\z|ParameterNode\z/) }
        # 代入の後にある、同じ並びか、その内側の文だけ
        placed = given.any? { |w| @parent[w].is_a?(Prism::StatementsNode) && w.location.start_offset < r.location.start_offset && descendants(@parent[w]).any? { _1.equal?(r) } }
        ks = given.map { |w| child_class(w.value) if w.is_a?(Prism::LocalVariableWriteNode) && !w.value.is_a?(Prism::LocalVariableReadNode) }.uniq
        ks[0] if placed && ks.size == 1
      end
    end

    def own(x, t, sure)
      case x
      when Prism::SelfNode then @edits[x] = -> { t }
      when Prism::DefNode, Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode, Prism::SuperNode, Prism::ForwardingSuperNode, Prism::BreakNode, Prism::DefinedNode, Prism::AliasMethodNode, Prism::NextNode then raise GiveUp
      when Prism::CallNode
        raise GiveUp if EVALS.include?(x.name)
        return if x.receiver && !x.receiver.is_a?(Prism::SelfNode)
        raise GiveUp if SCOPED.include?(x.name) && x.receiver.nil?

        tops = @nodes.grep(Prism::DefNode).any? { |d| d.name == x.name && d.receiver.nil? && enclosing(d, Prism::ClassNode, Prism::ModuleNode).nil? }
        # トップレベルのメソッドの中の self も、受け手になる
        raise GiveUp if tops && @nodes.grep(Prism::DefNode).any? { |d| d.name == x.name && d.receiver.nil? && self_read?(d) }

        if tops || Object.private_method_defined?(x.name)
          raise GiveUp if EVERY.any? { |k| k.method_defined?(x.name) } || @nodes.of(Prism::DefNode, Prism::SymbolNode).any? { |d| d.is_a?(Prism::DefNode) ? d.name == x.name && enclosing(d, Prism::ClassNode, Prism::ModuleNode) : d.unescaped == x.name.to_s }

          # `self.f` は、private のメソッドも呼べる
          raise GiveUp if x.receiver

          return
        end
        return if x.receiver

        # どこにもない名前は、受け手を書くと例外が変わる
        raise GiveUp unless method_names.include?(x.name) || EVERY.any? { |k| k.method_defined?(x.name) }

        # 引数のない名前が受け手になければ NameError。受け手を書くと NoMethodError になる
        raise GiveUp if x.variable_call? && !everywhere?(x.name, sure)

        # 受け手がこれらのクラスの値でなければ、どちらの例外になるか決められない
        having = EVERY.select { |k| k.method_defined?(x.name) }
        raise GiveUp if having.empty? && x.variable_call? && !sure

        known = "(#{having.map { |k| "#{t}.is_a?(#{k})" }.join(" || ")} ? #{t} : #{PREFIX}out_of_model(\"a name on a receiver that may not have it\"))" if x.variable_call? && !sure
        @edits[x] = -> { "#{known || t}.#{inner(x)}".b }
      else raise GiveUp if x.class.name.include?("InstanceVariable") || x.class.name.include?("ClassVariable")
      end
    end

    # 継承したクラスの値（sure があれば、そのクラスの値）なら、必ず name を持つか
    def everywhere?(name, sure)
      @nodes.grep(Prism::ClassNode).all? do |c|
        next true if sure && c.name != sure
        next true unless core_child?(c) && CORE.key?(c.superclass.name)

        CORE[c.superclass.name].method_defined?(name) || c.body.is_a?(Prism::StatementsNode) && c.body.body.any? { |d| d.is_a?(Prism::DefNode) && d.receiver.nil? && d.name == name }
      end
    end

    EVERY = [Array, Hash, String].freeze
    CORE = { Array:, Hash:, String: }.freeze
  end
end
