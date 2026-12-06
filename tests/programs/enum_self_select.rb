# 段階110: Enumerator 自身を書き換えるブロックを渡す select・reject・filter_map
# （docs/decisions/2026-12-06-enum-self-select.md）
# ブロックの中の e.next は Enumerator の位置を進めるが、select・reject・filter_map は覚えた配列を最初に読むだけなので、
# 配列の要素を順にブロックに渡し続ける。i 回目のブロックの e.next は、そのとき渡された要素と同じ値を返す

# next の値が正の要素を残す（渡された要素が正のものと同じ）
def pos_by_next(xs)
  e = xs.each
  e.select { |x| e.next > 0 }
end

# next の値が正の要素を除く
def nonpos_by_next(xs)
  e = xs.each
  e.reject { |x| e.next > 0 }
end

# 正の要素について、要素と next の値の和（要素の 2 倍）を集める。next は毎回呼ぶ
# （`x + e.next if x > 0` と書くと、正でない要素では next を呼ばないので位置がずれる）
def twice_pos(xs)
  e = xs.each
  e.filter_map do |x|
    y = e.next
    x + y if x > 0
  end
end

p pos_by_next([3, -1, 4, 0, 5])
p pos_by_next([])
p nonpos_by_next([3, -1, 4, 0, 5])
p twice_pos([3, -1, 4, 0, 5])
p twice_pos([-2])
