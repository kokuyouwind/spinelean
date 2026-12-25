# 割合にできない入力を 0 にする（docs/decisions/2026-12-25-numeric-conversions.md）
def ratio(input)
  Rational(input)
rescue ArgumentError, TypeError
  Rational(0, 1)
end
puts ratio("3/4"), ratio("none"), ratio(0.5), ratio(3), ratio(:half), ratio(nil)
