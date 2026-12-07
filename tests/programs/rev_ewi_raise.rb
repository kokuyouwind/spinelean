# n.times や Range の each の Enumerator（reverse_each で包んだものも）を each_with_index で回し、添字が上限に届いたら
# 例外で抜けて rescue に来る仕様（docs/decisions/2026-12-07-rev-ewi-raise.md）。

# (lo..hi).each.reverse_each.each_with_index で、後ろから m 個（添字 0 から）の要素に添字を掛けた和。m 個目で IndexError
def rev_ewi_raise(lo, hi, m)
  t = 0
  begin
    (lo..hi).each.reverse_each.each_with_index { |x, i| raise IndexError if i >= m; t += x * i }
  rescue IndexError
  end
  t
end

# n.times.each_with_index で、最初の m 個の値に添字を掛けた和（値と添字は同じなので平方の和）
def times_ewi_raise(n, m)
  t = 0
  begin
    n.times.each_with_index { |x, i| raise IndexError if i >= m; t += x * i }
  rescue IndexError
  end
  t
end

p rev_ewi_raise(1, 5, 2), rev_ewi_raise(1, 5, 10), rev_ewi_raise(3, 1, 1), rev_ewi_raise(-2, 2, 0)
p times_ewi_raise(5, 3), times_ewi_raise(4, 10), times_ewi_raise(0, 2), times_ewi_raise(3, -1)
