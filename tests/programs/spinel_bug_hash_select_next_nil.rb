# spinel-bug: reports/2026-12-12-hash-select-next-nil.md
# Hash の select・reject のブロックが `next 1 if ...` と最後の nil で Integer と nil を返すと、Spinel は C のコンパイルエラーになる
# （配列の select、Hash の filter_map、if 式で書いた同じ値は動く）
h = { a: 1, b: 2 }
p(h.select { |k, v| next 1 if v > 1; nil })
p(h.reject { |k| next 1 if k == :a; nil })
