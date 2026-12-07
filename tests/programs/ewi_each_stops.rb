# ブロックなしの each_with_index の Enumerator を each で回す。ブロックは要素と添字の2つを受け、
# 添字が m に達したら例外で抜け、rescue に来る（docs/decisions/2026-12-08-ewi-each-stops.md）。

# 配列の版: 最初の m 個の、要素に添字（0 から）を掛けた和
def ewi_upto(xs, m)
  t = 0
  begin
    xs.each_with_index.each { |x, i| raise IndexError if i >= m; t += x * i }
  rescue IndexError
  end
  t
end

# Range の版
def range_ewi_upto(lo, hi, m)
  t = 0
  begin
    (lo..hi).each_with_index.each { |x, i| raise IndexError if i >= m; t += x * i }
  rescue IndexError
  end
  t
end

p ewi_upto([3, 1, 4, 1, 5], 4)
p ewi_upto([2, 7], 5)
p ewi_upto([], 1)
p ewi_upto([9, 8], 0)
p range_ewi_upto(1, 5, 10)
p range_ewi_upto(1, 5, 3)
p range_ewi_upto(-2, 3, 0)
p range_ewi_upto(4, 1, 2)
