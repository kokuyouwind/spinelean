# 配列の each の Enumerator を reverse_each で包み、each_with_index で回して、添字が上限に届いたら break で抜ける仕様
# docs/decisions/2026-12-07-ewi-stops.md 。

# a.each.reverse_each.each_with_index で、後ろから m 個（添字 0 から）の要素に添字を掛けた和
def rev_ewi_upto(a, m)
  t = 0
  a.each.reverse_each.each_with_index { |x, i| break if i >= m; t += x * i }
  t
end

# a.each.reverse_each.reverse_each.each_with_index で、前から m 個の要素に添字を掛けた和
def rev2_ewi_upto(a, m)
  t = 0
  a.each.reverse_each.reverse_each.each_with_index { |x, i| break if i >= m; t += x * i }
  t
end

p rev_ewi_upto([4, 5, 6, 7], 2), rev_ewi_upto([4, 5, 6, 7], 10), rev_ewi_upto([], 1), rev_ewi_upto([3, 9], 0)
p rev2_ewi_upto([4, 5, 6, 7], 3), rev2_ewi_upto([4, 5, 6, 7], 10), rev2_ewi_upto([8], -1)
