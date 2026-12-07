# ブロックなしの each_with_index の Enumerator を filter_map で回す。ブロックは要素と添字の2つを受け、
# 添字が m に達したら例外で抜け、rescue に来る（docs/decisions/2026-12-08-ewi-filter-map-raise.md）。

# 配列の版: 回し切れば、添字より大きい要素について要素と添字の積を集めた配列。m 個目で抜けたら nil
def ewi_big_prod(xs, m)
  r = nil
  begin
    r = xs.each_with_index.filter_map { |x, i| raise IndexError if i >= m; x * i if x > i }
  rescue IndexError
  end
  r
end

# Range の版: 回し切れば、偶数の要素について要素と添字の和を集めた配列
def range_ewi_even_sum(lo, hi, m)
  r = nil
  begin
    r = (lo..hi).each_with_index.filter_map { |x, i| raise IndexError if i >= m; x + i if x % 2 == 0 }
  rescue IndexError
  end
  r
end

p ewi_big_prod([3, 1, 4, 1, 5], 5)
p ewi_big_prod([3, 1, 4, 1, 5], 4)
p ewi_big_prod([0, 0], 5)
p ewi_big_prod([], 0)
p ewi_big_prod([9, 8], 0)
p range_ewi_even_sum(1, 6, 10)
p range_ewi_even_sum(1, 6, 3)
p range_ewi_even_sum(-3, 3, 7)
p range_ewi_even_sum(4, 1, 0)
