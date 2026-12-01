# 段階20（each_with_index・Hash の puts・Float の sum）の目標プログラム。定理は lean/SpinelSem/Specs/IndexStats.lean。
# docs/decisions/2026-12-01-each-with-index.md

# 添字が偶数の位置の要素の和
def even_pos_sum(xs)
  s = 0
  xs.each_with_index { |x, i| s += x if i % 2 == 0 }
  s
end

# 要素と添字の積の和
def weighted_sum(xs)
  t = 0
  xs.each_with_index { |x, i| t += x * i }
  t
end

# t 以上の最初の要素の添字（なければ nil）
def index_at_least(xs, t)
  xs.each_with_index { |x, i| return i if x >= t }
  nil
end

# 要素から、最後に出てきた添字への Hash
def last_index(xs)
  h = {}
  xs.each_with_index { |x, i| h[x] = i }
  h
end

xs = [3, 1, 4, 1, 5, 9, 2, 6]
puts even_pos_sum(xs)
puts weighted_sum(xs)
puts index_at_least(xs, 5)
puts index_at_least(xs, 10) == nil
puts last_index(xs)
puts({"one" => 1, "two" => [0.1, 0.2, 0.3].sum, "none" => nil})
