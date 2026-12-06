# 段階111: 配列以外（Range）の each の Enumerator を、ブロックの中で同じ Enumerator の next を呼びながら回す。
# と、条件によって next を呼ばない回があるブロック（docs/decisions/2026-12-06-enum-range-self.md）
# map・select・reject・filter_map は覚えた Range を最初に読むだけなので、Range の要素を順にブロックに渡し続ける。
# i 回目のブロックの e.next は、そのとき渡された要素と同じ値を返す

# 要素と next の値の積（要素の 2 乗）を集める
def range_sq(lo, hi)
  e = (lo..hi).each
  e.map { |x| x * e.next }
end

# next の値が正の要素を残す
def range_pos_by_next(lo, hi)
  e = (lo..hi).each
  e.select { |x| e.next > 0 }
end

# next の値が正の要素を除く
def range_nonpos_by_next(lo, hi)
  e = (lo..hi).each
  e.reject { |x| e.next > 0 }
end

# 正の要素について、要素と next の値の和（要素の 2 倍）を集める。next は毎回呼ぶ
def range_twice_pos(lo, hi)
  e = (lo..hi).each
  e.filter_map do |x|
    y = e.next
    x + y if x > 0
  end
end

# 正の要素のときだけ next を呼ぶ。next の位置は「それまでに来た正の要素の数」になり、渡された要素とずれる
def shifted_pos(xs)
  e = xs.each
  e.filter_map { |x| x + e.next if x > 0 }
end

p range_sq(-2, 3)
p range_sq(3, 1)
p range_pos_by_next(-2, 3)
p range_nonpos_by_next(-2, 3)
p range_twice_pos(-1, 4)
p shifted_pos([3, -1, 4, 0, 5])
p shifted_pos([-1, -2])
p shifted_pos([1, 2, 3])
