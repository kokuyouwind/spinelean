# frozen_string_literal: true

require "prism"

module SourceRewrite
  # `def each(&k)` を持つクラスのあるファイルの `for`（docs/decisions/2026-12-28-core-reopen-rest.md）。
  # 意味論の `for` は、`each` に yield で呼ぶブロックを渡す。`&k` で受け取る each は Proc を待つので、ブロックを書いた呼び出しにする。
  #
  #   for x in c do y = x end     (x = x; y = y; (c).each { |v| x = v; y = x })
  #
  # for は変数の範囲を作らないので、中で代入する変数は先に外で置く（前に代入してあれば、その値のまま）。
  class ForPass < Pass
    private

    def plan
      return unless @nodes.grep(Prism::DefNode).any? { |d| d.name == :each && d.parameters&.block }

      @nodes.grep(Prism::ForNode).each { |n| loop_edit(n) unless plain?(n.collection) || heredocs_in?(n.collection) }
    end

    # 自作の each を呼ばないとわかるもの
    def plain?(c)
      c = c.body.body[0] while c.is_a?(Prism::ParenthesesNode) && c.body.is_a?(Prism::StatementsNode) && c.body.body.size == 1
      c.is_a?(Prism::RangeNode) || c.is_a?(Prism::ArrayNode)
    end

    def loop_edit(n)
      targets = case n.index
                when Prism::LocalVariableTargetNode then [n.index]
                when Prism::MultiTargetNode then n.index.rest || n.index.rights.any? ? [] : n.index.lefts
                else []
                end
      return if targets.empty? || !targets.all?(Prism::LocalVariableTargetNode)

      names = written(n)
      values = targets.map { temp }
      from = (n.do_keyword_loc || n.collection.location).end_offset
      @edits[n] = lambda do
        body = render(from, n.end_keyword_loc.start_offset, [n.statements].compact)
        "(#{names.map { |x| "#{x} = #{x}; " }.join}(#{text(n.collection)}).each { |#{values.join(", ")}| #{targets.zip(values).map { |t, v| "#{t.name} = #{v}" }.join("; ")};".b + body + "})".b
      end
    end

    # for の中で、for と同じ範囲の変数に代入する名前
    def written(n)
      names = []
      stack = [n.index, n.statements].compact
      while (x = stack.pop)
        names << x.name if x.class.name.match?(/LocalVariable\w*(?:Write|Target)Node\z/)
        next if [Prism::BlockNode, Prism::LambdaNode, Prism::DefNode, Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode].any? { x.is_a?(_1) }

        stack.concat(x.compact_child_nodes)
      end
      names.uniq
    end
  end
end
