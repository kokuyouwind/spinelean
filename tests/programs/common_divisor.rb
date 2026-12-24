# 名前を渡す inject で、全部の最大公約数を求める（docs/decisions/2026-12-24-inject-names.md）
def common_divisor(xs)
  xs.inject(0, :gcd)
end

p common_divisor([12, 18, 30])
p common_divisor([-4, 6])
p common_divisor([])
