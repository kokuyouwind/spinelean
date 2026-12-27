# spinel-bug: reports/2026-12-27-array-brackets-splats.md
# `Array[…]` の中の2つ以上の `*xs`（docs/decisions/2026-12-27-core-calls.md）
xs = [1, 2]
p Array[*xs, *nil, 3]
p Array[*xs, *xs]
