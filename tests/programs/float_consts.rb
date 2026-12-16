# Float の定数（INFINITY・NAN・EPSILON・MAX・MIN・DIG・MANT_DIG など。docs/decisions/2026-12-16-math-float-constants.md）

# 終わりが無限大の範囲での最初の条件を満たす値
def first_over(limit)
  (1..Float::INFINITY).each { |i| return i if i * i > limit }
end

# 2 つの Float が EPSILON の範囲で等しいか
def close?(a, b)
  (a - b).abs <= Float::EPSILON * [a.abs, b.abs].max
end

p Float::INFINITY
p(-Float::INFINITY)
p Float::INFINITY > Float::MAX
p Float::NAN.nan?
p Float::NAN == Float::NAN
p Float::EPSILON
p Float::MAX
p Float::MIN
p Float::MAX * 2
p Float::MIN / 2 > 0
p 1.0 + Float::EPSILON > 1.0
p 1.0 + Float::EPSILON / 2 == 1.0
p [Float::DIG, Float::MANT_DIG, Float::RADIX]
p [Float::MAX_EXP, Float::MIN_EXP, Float::MAX_10_EXP, Float::MIN_10_EXP]
p first_over(50)
p close?(0.1 + 0.2, 0.3)
p close?(1.0, 1.1)
p [3.5, Float::INFINITY, 1.25].min
p [3.5, -Float::INFINITY, 1.25].max
