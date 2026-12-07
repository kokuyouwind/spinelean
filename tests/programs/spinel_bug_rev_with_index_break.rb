# spinel-bug: reports/2026-12-07-rev-with-index-break.md
# reverse_each の Enumerator の with_index のブロックに break があり、break せずに回り終わる。
# CRuby は回り終わる。Spinel は NotImplementedError で止まる（break したときと、break のないブロックは同じ）。
t = 0
3.times.reverse_each.with_index(1) { |x, i| break if i > 5; t += x }
p t
