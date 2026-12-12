# Integer の Range のメソッドの続き（drop・one?・count・eql?・overlap?・bsearch・grep・grep_v・パターンつきの all?）。
# docs/decisions/2026-12-12-range-methods.md

# 半開区間の予定 [a, b) と [c, d) が重なるか
def clash?(a, b, c, d)
  (a...b).overlap?(c...d)
end

# 1 から n までに k がいくつあるか（0 か 1）
def hits(n, k)
  (1..n).count(k)
end

# 同じ区間か
def same_span?(a, b, c, d)
  (a..b).eql?(c..d)
end

# t 以上になる最初の平方の根
def isqrt_up(t)
  (0..t).bsearch { |v| v * v >= t }
end

p clash?(9, 12, 11, 13)
p clash?(9, 12, 12, 13)
p hits(5, 3)
p hits(5, 9)
p same_span?(1, 5, 1, 5)
p same_span?(1, 5, 1, 6)
p isqrt_up(20)
p((1..5).drop(2))
p((1..9).one? { |v| v % 7 == 0 })
p((1..10).grep(3..5))
p((1..10).grep_v(2..9) { |v| v * 10 })
p((1..10).all?(1..10))
