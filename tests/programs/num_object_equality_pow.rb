# 負の累乗が返す Rational と数の比べ方。文面に Rational と書いていないプログラムでも、値で比べる
# （docs/decisions/2026-12-24-num-object-equality.md）。

def pow2(n)
  2**n
end

x = pow2(-1)
p x == 0.5
p 0.5 == x
p x != 0.5
p x == 1
p 1 != x
p [x].count(0.5)
p [0.25, x].include?(0.5)
p [x] == [0.5]
