# spinel-bug: reports/2026-12-24-minmax-block-order.md
# ブロックつきの minmax がブロックに渡す順（docs/decisions/2026-12-24-binary-keys-symbols.md）
[3, 1, 2].minmax { |a, b| p [a, b]; a <=> b }
(1..3).minmax { |a, b| p [a, b]; a <=> b }
p [3, 1, 2].minmax { |a, b| break 7 if a == 1; a <=> b }
