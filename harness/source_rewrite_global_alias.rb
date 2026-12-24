# frozen_string_literal: true

module SourceRewrite
  # トップレベルの `alias $new $old` を消し、$new を $old と書く。別名をつけた後は、2つの名前が同じ変数を指す
  # （docs/decisions/2026-12-24-dynamic-definitions.md）。
  class GlobalAliasPass < Pass
    HIDDEN = /\b(?:global_variables|binding|eval|trace_var|untrace_var)\b/n
    USES = [Prism::GlobalVariableReadNode, Prism::GlobalVariableWriteNode, Prism::GlobalVariableTargetNode, Prism::GlobalVariableOperatorWriteNode,
            Prism::GlobalVariableOrWriteNode, Prism::GlobalVariableAndWriteNode].freeze

    private

    def plan
      aliases = @nodes.grep(Prism::AliasGlobalVariableNode)
      return if aliases.empty? || code.match?(HIDDEN)
      return unless aliases.all? { |a| @parent[@parent[a]].is_a?(Prism::ProgramNode) && [a.new_name, a.old_name].all?(Prism::GlobalVariableReadNode) }

      cells = {}
      last = {}
      aliases.each do |a|
        cells[a.new_name.name] = cells.fetch(a.old_name.name, a.old_name.name)
        last[a.new_name.name] = a
      end
      # 組み込みの変数の名前は、組み込みのメソッドも使う
      return if last.keys.any? { |n| Kernel.global_variables.include?(n) }

      uses = @nodes.select { |n| USES.include?(n.class) && last.key?(n.name) && !@parent[n].is_a?(Prism::AliasGlobalVariableNode) }
      return unless uses.all? { |n| after?(n, last[n.name]) && enclosing(n, Prism::DefinedNode).nil? }

      aliases.each { |a| @edits[a] = -> { "\n" * a.slice.b.count("\n") } }
      uses.each { |n| @edits[n] = -> { cells[n.name].to_s.b + render(n.location.start_offset + n.name.to_s.bytesize, n.location.end_offset, n.compact_child_nodes) } }
    end

    # n が動くのは、別名 a をつけた後だけか
    def after?(n, a)
      n.location.start_offset > a.location.start_offset || (enclosing(n, Prism::DefNode) && defines_only?(a))
    end
  end
end
