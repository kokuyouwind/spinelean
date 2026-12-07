# ブロックなしの each_with_index の Enumerator を map で回す。ブロックは要素と添字の2つを受け、
# 添字が m に達したら例外で抜け、rescue に来る（docs/decisions/2026-12-08-ewi-map-raise.md）。

# 配列の版: 回し切れば、要素に添字（0 から）を掛けた途中の和の配列。m 個目で抜けたら nil
def ewi_prefix(xs, m)
  r = nil
  t = 0
  begin
    r = xs.each_with_index.map { |x, i| raise IndexError if i >= m; t += x * i }
  rescue IndexError
  end
  r
end

# Range の版
def range_ewi_prefix(lo, hi, m)
  r = nil
  t = 0
  begin
    r = (lo..hi).each_with_index.map { |x, i| raise IndexError if i >= m; t += x * i }
  rescue IndexError
  end
  r
end

p ewi_prefix([3, 1, 4, 1, 5], 5)
p ewi_prefix([3, 1, 4, 1, 5], 4)
p ewi_prefix([2, 7], 5)
p ewi_prefix([], 0)
p ewi_prefix([9, 8], 0)
p range_ewi_prefix(1, 5, 10)
p range_ewi_prefix(1, 5, 3)
p range_ewi_prefix(-2, 3, 6)
p range_ewi_prefix(4, 1, 0)
