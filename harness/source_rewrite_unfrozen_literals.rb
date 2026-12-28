# frozen_string_literal: true

module SourceRewrite
  # `# frozen_string_literal: false` と書いたファイルの文字列リテラル（docs/decisions/2026-12-28-block-delivery.md）。
  #
  #   s = "bar"; u = +s; u << "x"    s = +"bar"; u = +s; u << "x"
  #
  # 何も書かないファイルのリテラルは、`+s` が写しを返す。`false` と書くと、書き換えできるふつうの String なので、`+s` は s を返す。
  # 意味論のリテラルは同一性を持たないので、書き換えできる新しい String を作る形にする。`+x` のあるファイルだけに使う。
  # 印が効いているかは、Prism がリテラルに付ける `mutable?` で見る（ふつうのコメントの中の同じ文字や、後の `true` に惑わされない）
  class UnfrozenLiteralPass < Pass
    # リテラルのまま読むところ
    KEPT = [Prism::InterpolatedStringNode, Prism::InterpolatedSymbolNode, Prism::InterpolatedRegularExpressionNode, Prism::InterpolatedXStringNode, Prism::WhenNode, Prism::InNode].freeze

    def self.seen?(source) = source.b.match?(/^\s*#.*\bfrozen[_-]string[_-]literal\b/ni) && source.b.match?(/\+\s*[a-z_@$(]|\+@/n)

    private

    def plan
      text = ->(n) { n.is_a?(Prism::StringNode) || n.is_a?(Prism::InterpolatedStringNode) }
      return if @nodes.grep(Prism::CallNode).none? { |n| n.name == :+@ && !text.(n.receiver) } && !@src.match?(/:\+@|["']\+@["']/n)

      return if own_plus?

      @nodes.grep(Prism::StringNode).each { |n| @edits[n] = -> { "(+#{inner(n)})" } if n.mutable? && stored?(n) }
    end

    # String の `+@` を、ファイルが定義し直しうるか
    def own_plus?
      @src.match?(/\bString\b|\brefine\b/n) && (@nodes.grep(Prism::DefNode).any? { _1.name == :+@ } || @src.match?(/:\+@|["']\+@["']|\balias\s+\+@/n))
    end

    # 値として渡るリテラルか
    def stored?(n)
      return false unless n.opening_loc && !n.opening.start_with?("<<")

      up = @parent[n]
      case up
      when *KEPT then false
      when Prism::AssocNode then !up.key.equal?(n)
      when Prism::ArgumentsNode then !@parent[up].is_a?(Prism::CallNode) || keeps?(@parent[up].name)
      when Prism::CallNode then !up.receiver.equal?(n) || RETURNS_SELF.include?(up.name)
      else true
      end
    end

    # 渡した文字列を、後で同じものとして取り出せるメソッド
    STORES = %i[new [] []= << push append unshift prepend insert store fill call yield send __send__ public_send instance_variable_set tap then itself freeze].freeze

    # 受け手の文字列そのものを返すか、ブロックに渡すメソッド
    RETURNS_SELF = %i[itself tap then yield_self instance_eval instance_exec].freeze

    def keeps?(name) = STORES.include?(name) || (@defined ||= @nodes.grep(Prism::DefNode).map(&:name)).include?(name)
  end
end
