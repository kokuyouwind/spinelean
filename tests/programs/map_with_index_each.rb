# spinel-bug: reports/2026-12-05-with-index-enumerator-each-value.md
# spinel-bug: reports/2026-12-03-enumerator-map-each-with-index.md
# 段階105: 覚えたメソッドがブロックの値を使う Enumerator の each・each_with_index・with_index
# （docs/decisions/2026-12-06-enumerator-block-value.md）

# 要素に 1 から数えた番号をかける
def weighted(xs)
  xs.map.with_index(1).each { |x, i| x * i }
end

# 同じことを、ブロックつきの with_index でする
def weighted_direct(xs)
  xs.map.with_index(1) { |x, i| x * i }
end

# ブロックなしの with_index(1) が返す Enumerator を変数に入れてから each を呼ぶ
def weighted_stored(xs)
  e = xs.map.with_index(1)
  e.each { |x, i| x * i }
end

# 要素に 0 から数えた添字を足す
def shifted(xs)
  xs.map.each_with_index { |x, i| x + i }
end

# map の Enumerator の each は map と同じ
def doubled(xs)
  xs.map.each { |x| x * 2 }
end

# 添字が偶数の要素だけ（select の Enumerator の with_index）
def even_slots(xs)
  xs.select.with_index { |x, i| i % 2 == 0 }
end

# ブロックの最後で外の変数に書いても、値はブロックの最後の式
def labels(xs)
  n = 0
  r = xs.map.with_index(10).each do |x, i|
    n += x
    "#{i}:#{x}"
  end
  [r, n]
end

# ブロックの最後の多重代入の値は、右辺を並べた配列
def pairs(xs)
  xs.map.each { |x| a, b = x, x * 2 }
end

# メソッドの最後の多重代入の値も同じ
def swap_value(a, b)
  a, b = b, a
end

p weighted([3, 4, 5])
p weighted_direct([3, 4, 5])
p weighted_stored([3, 4, 5])
p shifted([10, 20, 30])
p doubled([1, 2, 3])
p even_slots([5, 6, 7, 8, 9])
p labels([1, 2])
p weighted([])
p pairs([1, 2])
p swap_value(1, 2)
