# 段階115: ブロックなしの reverse_each の Enumerator を map で回す形と、ブロックつきの Array#reverse_each（docs/decisions/2026-12-06-reverse-each.md）

# 後ろから順に m 倍した値の配列
def rev_scaled(xs, m)
  e = xs.reverse_each
  e.map { |x| x * m }
end

# 下の桁から並べた数字 ds を b 進数として読んだ値（ホーナー法。上の桁から順に足す）
def horner(ds, b)
  n = 0
  ds.reverse_each { |d| n = n * b + d }
  n
end

p rev_scaled([1, 2, 3], 10)
p rev_scaled([], 3)
p horner([3, 2, 1], 10)
p horner([1, 0, 1, 1], 2)
p horner([], 7)
