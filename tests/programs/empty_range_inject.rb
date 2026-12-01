# spinel-bug: reports/2026-12-01-empty-range-inject.md
# 段階19: 空の Range の inject（初期値なし）。CRuby は nil、Spinel は始点（builtins/enumerable.rb の `acc = first`）
n = 0
puts (5..n).inject { |a, x| a + x } == nil
puts (5...5).reduce { |a, x| a + x } == nil
puts (5..n).inject(1) { |a, x| a + x }
