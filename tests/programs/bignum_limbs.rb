# 2**64 を基数にした上の桁・下の桁への分割と結合（docs/decisions/2026-12-18-bignum.md）。
# 基数の 2**64 は int64 に収まらないので、Spinel でも Bignum になり、それを含む演算は多倍長で計算する
def hi(x)
  x / 2 ** 64
end

def lo(x)
  x % 2 ** 64
end

def join(h, l)
  h * 2 ** 64 + l
end

x = 2 ** 100 + 12345
p hi(x)
p lo(x)
p join(hi(x), lo(x)) == x
y = -(3 ** 70)
p hi(y)
p lo(y)
p join(hi(y), lo(y)) == y
p lo(7)
p join(0, 5)
p join(1, 0)
