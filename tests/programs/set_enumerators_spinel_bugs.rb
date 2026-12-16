# Set のブロックなしの map を with_index に渡す形（Spinel は LocalJumpError。docs/decisions/2026-12-16-set-enumerators.md）
# spinel-bug: reports/2026-12-16-set-map-with-index.md
x = Set[1, 2, 3, 4, 5]
p(x.map.with_index { |v, i| v * i })
