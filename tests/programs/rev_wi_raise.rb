# reverse_each で包んだ Enumerator をブロックつきの with_index(1) で回し、添字が上限を越えたら例外で抜ける
# （docs/decisions/2026-12-07-rev-wi-raise.md）。break で抜ける形と違い、Spinel も CRuby と一致する。

# reverse_each で包んだ n.times を with_index(1) で回し、添字が m を越えたら IndexError で抜ける
def rev_wraise(n, m)
  t = 0
  begin
    n.times.reverse_each.with_index(1) { |x, i| raise IndexError if i > m; t += x * i }
  rescue IndexError
  end
  t
end

# reverse_each で包んだ Range の each を with_index(1) で回し、添字が m を越えたら IndexError で抜ける
def range_rev_wraise(lo, hi, m)
  t = 0
  begin
    (lo..hi).each.reverse_each.with_index(1) { |x, i| raise IndexError if i > m; t += x * i }
  rescue IndexError
  end
  t
end

p rev_wraise(5, 10)
p rev_wraise(5, 2)
p rev_wraise(0, 1)
p rev_wraise(4, 0)
p range_rev_wraise(3, 7, 10)
p range_rev_wraise(3, 7, 2)
p range_rev_wraise(5, 4, 3)
p range_rev_wraise(-2, 2, 4)
