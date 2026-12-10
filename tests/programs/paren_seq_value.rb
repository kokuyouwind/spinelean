# 括弧の中の文の並び（(a; b)）の値を使う形。値は最後の文の値で、中で代入した変数は括弧の外でも見える
# （docs/decisions/2026-12-11-paren-seq-value.md）。

# (n + 1) の2乗。y は括弧の外でも見える
def sq_next(n)
  x = (y = n + 1; y * y)
  x + y - y
end

# 1 から n までの和の2倍。括弧の中に while があり、並びの値は最後の s * 2
def tri2(n)
  r = (s = 0; i = 0; while i < n; i += 1; s += i; end; s * 2)
  r
end

# 三項演算子の両方の枝が括弧の中の並び。どちらの枝でも u に代入し、括弧の外で u を足す
def pick(n)
  q = (n > 2 ? (u = n; u * 10) : (u = -n; u))
  q + u
end

p sq_next(0), sq_next(3), sq_next(-5)
p tri2(0), tri2(1), tri2(4)
p pick(3), pick(2), pick(-1)
p((t = 2; t * t), (t; t + 1))
