# 分子や分母が 64 ビットに収まらない Rational。もとの値が大きければ、Spinel も CRuby と同じ正確な値にする
big = 2**70
a = Rational(big, 3)
p a, a + 1, a * Rational(3, 2), a - a, -a
p a.floor, a.ceil, a.round, a.truncate, a.numerator, a.denominator
p a <=> Rational(big + 1, 3), a == Rational(big * 2, 6)
p Rational(1, big) * big
p Rational(7, 2).round, Rational(-7, 2).round, Integer(Rational(-7, 2))
p Integer(Rational(7, 2), exception: false)
