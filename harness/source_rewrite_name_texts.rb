# frozen_string_literal: true

module SourceRewrite
  # 送るメソッドの名前を、文字列のリテラルだけから組み立てる書き方を、名前のリテラルにする（docs/decisions/2026-12-30-class-body-stops.md）。
  # 後の段は、リテラルの名前だけを、呼ぶ先のわかる呼び出しとして読む。
  #
  #   o.public_send("pu" + "b")                  o.public_send(:pub)
  #   o.send(("sh" + "ow").to_sym, 1)            o.send(:show, 1)
  #
  # 見えないメソッドや自作の `new` を持つファイルだけを書き換える。ほかのファイルは、名前が動くときに決まるものとして読める。
  class NameTextPass < Pass
    TAKERS = %i[send __send__ public_send method].freeze
    HIDES = %i[private protected private_class_method].freeze

    private

    def plan
      return unless @nodes.grep(Prism::CallNode).any? { |n| HIDES.include?(n.name) && n.receiver.nil? } || @nodes.grep(Prism::DefNode).any? { |d| %i[new allocate].include?(d.name) }
      # 文字列の演算や、送る呼び出しそのものを定義し直しているかもしれない
      return if method_names.intersect?([*TAKERS, :+, :to_sym, :to_s]) || @nodes.of(Prism::ClassNode, Prism::ModuleNode).any? { |c| %i[String Symbol].include?(c.name) } || code.match?(/\b(?:refine|using|prepend|eval|class_eval|class_exec|module_eval)\b/n)

      @nodes.grep(Prism::CallNode).each do |n|
        a = n.arguments&.arguments&.first
        next if !TAKERS.include?(n.name) || a.nil? || a.is_a?(Prism::SymbolNode) || a.is_a?(Prism::StringNode) || a.slice.include?("\n")

        name = built(a)
        @edits[a] = -> { ":#{name}".b } if name&.match?(/\A[a-zA-Z_]\w*[?!=]?\z/)
      end
    end

    # 式 n が組み立てる名前。リテラルだけで決まらなければ nil
    def built(n)
      case n
      when Prism::StringNode, Prism::SymbolNode then n.unescaped if !heredoc?(n) && n.unescaped.valid_encoding?
      when Prism::ParenthesesNode, Prism::EmbeddedStatementsNode
        b = n.is_a?(Prism::ParenthesesNode) ? n.body : n.statements
        built(b.body[0]) if b.is_a?(Prism::StatementsNode) && b.body.size == 1
      when Prism::InterpolatedStringNode, Prism::InterpolatedSymbolNode
        return if heredoc?(n)

        texts = n.parts.map { built(_1) }
        texts.join if texts.none?(&:nil?)
      when Prism::CallNode
        return if n.receiver.nil? || n.block || n.safe_navigation?

        as = n.arguments&.arguments || []
        return built(n.receiver) if %i[to_sym to_s].include?(n.name) && as.empty?
        return unless n.name == :+ && as.size == 1 && [n.receiver, as[0]].all? { |x| text?(x) }

        [built(n.receiver), built(as[0])].then { |x, y| x + y if x && y }
      end
    end

    # 値が String の式か（Symbol には `+` がない）
    def text?(n)
      case n
      when Prism::StringNode, Prism::InterpolatedStringNode then true
      when Prism::ParenthesesNode then n.body.is_a?(Prism::StatementsNode) && n.body.body.size == 1 && text?(n.body.body[0])
      when Prism::CallNode then n.name == :to_s || n.name == :+
      else false
      end
    end
  end
end
