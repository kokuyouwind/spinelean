# reverse_each で包んだ Enumerator の with_index(1) が作る Enumerator を each で回し、添字が上限を越えたら例外で抜ける
# （docs/decisions/2026-12-08-rev-wi-each-raise.md）。

# reverse_each で包んだ n.times の with_index(1) の Enumerator を each で回し、添字が m を越えたら IndexError で抜ける
def rev_weach(n, m)
  t = 0
  begin
    n.times.reverse_each.with_index(1).each { |x, i| raise IndexError if i > m; t += x * i }
  rescue IndexError
  end
  t
end

# reverse_each で包んだ Range の each の with_index(1) の Enumerator を each で回し、添字が m を越えたら IndexError で抜ける
def range_rev_weach(lo, hi, m)
  t = 0
  begin
    (lo..hi).each.reverse_each.with_index(1).each { |x, i| raise IndexError if i > m; t += x * i }
  rescue IndexError
  end
  t
end

p rev_weach(5, 10)
p rev_weach(5, 2)
p rev_weach(0, 1)
p rev_weach(4, 0)
p range_rev_weach(3, 7, 10)
p range_rev_weach(3, 7, 2)
p range_rev_weach(5, 4, 3)
p range_rev_weach(-2, 2, 4)
