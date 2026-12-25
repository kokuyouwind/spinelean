# 大きい分子・分母の Rational と、Float や数でない相手との計算、数でない値を渡す Rational()・Complex()
# （docs/decisions/2026-12-24-rational-operands.md）
def t
  p yield
rescue => e
  puts "#{e.class}: #{e.message}"
end

# 分子・分母が 2^31 を越えても、int64 に収まれば正確に計算する
a = Rational(9007199254740993, 4)
b = Rational(7, 6000000000)
t { a + b.numerator }
t { a * b }
t { a <=> Rational(9007199254740992, 4) }
t { a.round }
t { Rational(6442450941, 4294967294) }
t { "12345678901234/8".to_r }

# Float の相手
r = Rational(7, 2)
inf = Float::INFINITY
[1.5, -1.5, 0.0, inf, -inf, Float::NAN].each do |y|
  t { r.div(y) }
  t { r % y }
  t { r.divmod(y) }
  t { r.remainder(y) }
end

# 数でない相手
[nil, true, :s, "x", [1], { a: 1 }].each do |y|
  t { r + y }
  t { r.divmod(y) }
  t { r.fdiv(y) }
  t { Complex(1, 2).coerce(y) }
end

# 数でない値を渡す変換
[nil, true, :s, "x", [1], { a: 1 }, 1..2].each do |y|
  t { Rational(y) }
  t { Rational(y, 2) }
  t { Rational(2, y, exception: false) }
  t { Complex(y) }
  t { Complex(2, y) }
end

t { Math.sqrt(Rational(9, 4)) }
case Rational(1, 2)
when Rational(1, 2) then puts "half"
end
