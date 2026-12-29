# frozen_string_literal: true

module SourceRewrite
  # クラスとモジュールの中の `self.f(1)` のうち、f がトップレベルの def の名前のもの（docs/decisions/2026-12-30-reopen-and-conversion-stops.md）。
  # トップレベルの def は Object の private のメソッドで、`self.f` と書いたときだけ、受け手を書いても呼べる。意味論は受け手の式の形を持たず、
  # private を断るので、受け手のない呼び出しにする。
  #
  #   def f(v) = v
  #   class K; def g = self.f(1); end      class K; def g = f(1); end
  class SelfReceiverPass < Pass
    private

    def plan
      names = @root.statements.body.grep(Prism::DefNode).select { _1.receiver.nil? }.map(&:name)
      return if names.empty?

      @nodes.grep(Prism::CallNode).each do |n|
        next unless n.receiver.is_a?(Prism::SelfNode) && names.include?(n.name) && !n.attribute_write? && !n.safe_navigation? && n.message_loc && n.call_operator_loc
        c = enclosing(n, Prism::ClassNode, Prism::ModuleNode)
        # 同じクラスにも f があれば、`self.f` はそちらを呼ぶ
        next if c.nil? || heredocs_in?(n) || @nodes.grep(Prism::DefNode).any? { |d| d.name == n.name && enclosing(d, Prism::ClassNode, Prism::ModuleNode)&.name == c.name }

        # 引数も括弧もない名前は、変数と読み違えないように括弧を付ける
        bare = n.arguments.nil? && n.opening_loc.nil?
        gap = "\n" * @src.byteslice(n.location.start_offset, n.message_loc.start_offset - n.location.start_offset).count("\n")
        @edits[n] = lambda do
          at = n.message_loc.end_offset
          "#{gap}#{n.message}#{"()" if bare}".b + render(at, n.location.end_offset, [n.arguments, n.block].compact)
        end
      end
    end
  end
end
