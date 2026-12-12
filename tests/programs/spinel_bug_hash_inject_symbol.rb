# spinel-bug: reports/2026-12-12-hash-inject-symbol-block.md
# Hash の inject に &:+ を渡すと、Spinel は実行時に NoMethodError（undefined method 'inject' for an instance of Hash）で止まる
# （同じ形をブロック { |x, y| x + y } で書くと動く）
h = { a: 1, b: 2 }
p h.inject { |x, y| x + y }
p h.inject(&:+)
