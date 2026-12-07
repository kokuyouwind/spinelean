# with_index(1) の Enumerator の each を、Range と配列の each の Enumerator について回す。
# ブロックは添字が m を越えたら例外で抜け、rescue に来る（docs/decisions/2026-12-07-wi-each-stops.md）。

# 添字つきの和: x に添字（1 から）を掛けて足す。添字が m を越えたら IndexError で抜ける
def wsum_upto(lo, hi, m)
  t = 0
  begin
    (lo..hi).each.with_index(1).each { |x, i| raise IndexError if i > m; t += x * i }
  rescue IndexError
  end
  t
end

# 配列の版: 最初の m 個の、添字つきの和
def arr_wsum_upto(xs, m)
  t = 0
  begin
    xs.each.with_index(1).each { |x, i| raise IndexError if i > m; t += x * i }
  rescue IndexError
  end
  t
end

p wsum_upto(1, 5, 10)
p wsum_upto(1, 5, 3)
p wsum_upto(-2, 3, 0)
p wsum_upto(4, 1, 2)
p arr_wsum_upto([3, 1, 4, 1, 5], 4)
p arr_wsum_upto([2, 7], 5)
p arr_wsum_upto([], 1)
