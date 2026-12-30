# frozen_string_literal: true

module SourceRewrite
  # 代わりのクラスに置き換える組み込みのクラス（Thread・Fiber）を、メソッドを足すためだけに開く文の見分け方
  # （docs/decisions/2026-12-30-file-thread-block-stops.md）。
  #
  #   class Thread; def tag = "t#{value}"; end
  #   module Name; def label = "thread #{value}"; end; Thread.include(Name)    # 前の段が `class Thread; include Name; end` にしたもの
  #
  # 足すメソッドが、組み込みにも代わりのクラスにもない名前で、代わりのクラスのインスタンス変数を読まなければ、代わりのクラスに足しても同じに動く。
  module AddedMethods
    # 組み込みが中で呼ぶ名前
    CALLED = /\A(?:to_\w+|respond_to.*|method_missing|initialize\w*|coerce|inspect|hash|each|call|marshal_\w+|_\w+)\z/

    VALUES = [Prism::IntegerNode, Prism::FloatNode, Prism::StringNode, Prism::SymbolNode].freeze

    private

    # n が、組み込みのクラス klass にメソッドを足すだけの `class K; …; end` か。open は、足すメソッドの中から受け手なしで呼んでよい klass のメソッド
    def adds_methods?(n, klass, open)
      return false unless n.is_a?(Prism::ClassNode) && n.superclass.nil? && n.constant_path.is_a?(Prism::ConstantReadNode) && n.name.to_s == klass.name && whole_statement?(n)

      body_statements(n).all? do |s|
        next adds_method?(s, klass, open) if s.is_a?(Prism::DefNode)

        s.is_a?(Prism::CallNode) && s.receiver.nil? && %i[include prepend].include?(s.name) && s.block.nil? &&
          (s.arguments&.arguments || []).all? { |a| a.is_a?(Prism::ConstantReadNode) && plain_module?(a.name, klass, open) }
      end
    end

    # `5.instance_eval { … }` のように、書いた値で、Thread も Fiber も書かないブロックを動かすだけなら、instance_eval の語を除いた文面。
    # ブロックの中の self は、スレッドや Fiber と関わらない
    def without_value_evals(text)
      calls = @nodes.of(Prism::CallNode).select { |n| n.name == :instance_eval }
      return text unless calls.any? && calls.size == code.scan(/\binstance_eval\b/n).size
      return text unless calls.all? { |n| VALUES.any? { |k| n.receiver.is_a?(k) } && n.block.is_a?(Prism::BlockNode) && !n.block.slice.match?(/\b(?:Thread|Fiber)\b/) }

      text.gsub(/\binstance_eval\b/n, "then")
    end

    def whole_statement?(n) = @root.statements.body.any? { _1.equal?(n) }

    def body_statements(n) = n.body.nil? ? [] : n.body.is_a?(Prism::StatementsNode) ? n.body.body : [n.body]

    # `private def f; …; end` の def も数えた、本体の文。def でないものはそのまま
    def body_defs(n)
      body_statements(n).map do |s|
        next s unless s.is_a?(Prism::CallNode) && s.receiver.nil? && %i[private protected public].include?(s.name) && s.block.nil?

        as = s.arguments&.arguments || []
        as.size == 1 && as[0].is_a?(Prism::DefNode) ? as[0] : s
      end
    end

    # モジュール name の中身が、メソッドの定義だけか
    def plain_module?(name, klass, open)
      ms = @nodes.of(Prism::ClassNode, Prism::ModuleNode, Prism::ConstantWriteNode).select { |c| c.name == name }
      ms.size == 1 && ms[0].is_a?(Prism::ModuleNode) && whole_statement?(ms[0]) && body_statements(ms[0]).all? { |s| s.is_a?(Prism::DefNode) && adds_method?(s, klass, open) }
    end

    def adds_method?(d, klass, open)
      return false unless d.receiver.nil? && d.name.match?(/\A[a-z]\w*[?!]?\z/) && !d.name.match?(CALLED) && !klass.method_defined?(d.name) && !klass.private_method_defined?(d.name)

      descendants(d).drop(1).none? do |x|
        case x
        when Prism::CallNode then (x.receiver.nil? || x.receiver.is_a?(Prism::SelfNode)) && klass.instance_methods(false).include?(x.name) && !open.include?(x.name)
        when Prism::DefNode, Prism::SuperNode, Prism::ForwardingSuperNode, Prism::DefinedNode then true
        else x.class.name.match?(/::(?:InstanceVariable|ClassVariable)/)
        end
      end
    end
  end
end
