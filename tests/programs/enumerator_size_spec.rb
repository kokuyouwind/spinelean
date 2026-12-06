# spinel-bug: reports/2026-12-07-enumerator-size-snapshot.md
# 段階123: ArithmeticSequence でない Enumerator の size の仕様（docs/decisions/2026-12-07-enumerator-size.md）。
# size は呼んだ時点の受け手で数える。Spinel は作ったときの長さを返す（T19）

# map の Enumerator を作ってから配列に足すと、size は足したあとの長さ
def grown_size(a, x)
  e = a.map
  a.push(x)
  e.size
end

# n 個ずつに分けたときの組の数
def slices(a, n)
  a.each_slice(n).size
end

# 幅 n の窓の数
def windows(a, n)
  a.each_cons(n).size
end

p grown_size([1, 2, 3], 4), grown_size([], 1)
p slices([1, 2, 3, 4, 5], 2), slices([1, 2], 5), slices([], 3)
p windows([1, 2, 3, 4, 5], 2), windows([1, 2], 5)
