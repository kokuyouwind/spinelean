# frozen_string_literal: true

module SourceRewrite
  # NameError・NoMethodError の `e.name`（docs/decisions/2026-12-25-basic-object-new.md）。意味論の例外は message しか持たないので、
  # message から取り出す。
  #
  #   rescue NoMethodError => e; p e.name     rescue NoMethodError => e; p __sr_error_name(e)
  #
  # message を自分で書いた NameError があるファイルと、名前を文字列で渡しうるファイル（`undef_method` なども。name が String になることがある）は書き換えない
  class ErrorNamePass < Pass
    include Prelude

    FN = "#{PREFIX}error_name"
    # name が文字列になることがあるもの、例外を作り直すもの
    MADE = /\.exception\b|\b(?:undef|undef_method|remove_method)\b/n
    ERRORS = %i[NameError NoMethodError].freeze
    SENDS = %i[send __send__ public_send const_get const_set instance_variable_get instance_variable_set class_variable_get].freeze
    TAKES_NAMES = %i[inject reduce instance_method public_instance_method method public_method undef_method remove_method alias_method remove_const
                     public private protected module_function private_class_method public_class_method private_constant define_method attr attr_reader attr_writer attr_accessor].freeze

    private

    def plan
      reads = @nodes.grep(Prism::CallNode).select { |n| read?(n) }
      return if reads.empty? || SENDS.intersect?(method_names) || own_name? || helpers_redefined? || code.match?(MADE) || @nodes.of(Prism::ConstantReadNode, Prism::ConstantPathNode).any? { |n| made?(n) } || string_named?

      reads.each { |n| @edits[n] = -> { "#{FN}(#{text(n.receiver)})" } }
      prepend_definitions { "def #{FN}(e); return e.name unless e.is_a?(NameError); t = e.message; #{body}; end;" }
    end

    # 後の段が、文字列の中の method などをメソッドの一覧を見る呼び出しと取り違えないように、空白をとって比べる
    def body
      kinds = ["undefined method", "private method", "protected method", "undefined local variable or method"].map { |k| k.delete(" ").inspect }.join(", ")
      "if [#{kinds}].index(t.split(\"'\")[0].delete(\" \")); t.split(\"'\")[1].to_sym; " \
        "elsif t.start_with?(\"uninitialized constant \") && t.index(\"(\").nil?; t.split(\" \")[2].split(\"::\").last.to_sym; " \
        "else #{PREFIX}out_of_model(\"name of an exception with another message\"); end"
    end

    # NameError が、受け取る所と種類を調べる所のほかに書いてあるか（message を自分で書いて起こすもの、継承したクラス）
    def made?(n)
      return false unless (n.is_a?(Prism::ConstantReadNode) || n.is_a?(Prism::ConstantPathNode)) && ERRORS.include?(n.name)

      up = @parent[n]
      up = @parent[up] if up.is_a?(Prism::ArgumentsNode)
      !up.is_a?(Prism::RescueNode) && !up.is_a?(Prism::WhenNode) && !(up.is_a?(Prism::CallNode) && %i[is_a? kind_of? instance_of? === ==].include?(up.name))
    end

    # 例外が、CRuby のものと違う `name` を持ちうるか。例外でないクラスの `name` は、rescue で受け取った値には届かない
    def own_name?
      errors = CORE_ERRORS.to_h { [_1, true] }
      @nodes.grep(Prism::ClassNode).each { |c| errors[c.name] = true if c.superclass && (!c.superclass.respond_to?(:name) || errors[c.superclass.name]) }
      @nodes.any? do |n|
        defines = case n
                  when Prism::DefNode then n.name == :name
                  when Prism::AliasMethodNode then n.new_name.slice == "name"
                  when Prism::CallNode then n.receiver.nil? && %i[attr attr_reader attr_accessor define_method alias_method delegate def_delegator def_delegators].include?(n.name) && n.arguments&.arguments&.any? { |a| a.respond_to?(:unescaped) && a.unescaped == "name" }
                  end
        next false unless defines

        c = enclosing(n, Prism::ClassNode, Prism::ModuleNode, Prism::BlockNode)
        !c.is_a?(Prism::ClassNode) || errors[c.name] || CORE_NAMES.include?(c.name)
      end
    end

    def read?(n)
      n.is_a?(Prism::CallNode) && n.name == :name && n.arguments.nil? && n.block.nil? && !n.safe_navigation? &&
        (rescue_variable?(n.receiver) || n.receiver.is_a?(Prism::GlobalVariableReadNode) && n.receiver.name == :$!)
    end

    # まだ Symbol になっていない名前の文字列を渡すと、NameError の name は String になる
    def string_named?
      @nodes.any? do |c|
        next !(c.expression.nil? || c.expression.is_a?(Prism::SymbolNode) || c.expression.is_a?(Prism::LocalVariableReadNode)) if c.is_a?(Prism::BlockArgumentNode)
        next false unless c.is_a?(Prism::CallNode) && c.arguments

        as = c.arguments.arguments
        next !as[0].is_a?(Prism::SymbolNode) if SENDS.include?(c.name)

        TAKES_NAMES.include?(c.name) && as.any? { |a| !nameless?(a) } && !(c.block.is_a?(Prism::BlockNode) && %i[inject reduce].include?(c.name))
      end
    end

    # String の名前にならない引数
    def nameless?(a)
      return true if [Prism::SymbolNode, Prism::DefNode, Prism::IntegerNode, Prism::FloatNode].any? { |k| a.is_a?(k) }
      return false unless a.is_a?(Prism::LocalVariableReadNode)

      ways = @nodes.select { |x| x.respond_to?(:name) && x.name == a.name && x.class.name.match?(/LocalVariable\w*(?:Write|Target)Node|ParameterNode/) }
      ways.any? && ways.all? { |x| x.is_a?(Prism::LocalVariableWriteNode) && [Prism::SymbolNode, Prism::IntegerNode, Prism::FloatNode].any? { |k| x.value.is_a?(k) } }
    end
  end
end
