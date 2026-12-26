# Integer を Rational で割った余り。途中の値は64ビットに収まらないが、余りは割る数より小さいので収まる
# （docs/decisions/2026-12-25-int-overflow.md）
STEP = Rational(5478591081, 3779448353383751795)

def phase(n, r) = n % r

p phase(-31326420396634, STEP), phase(7, Rational(-3, 2))
p(-31326420396634.modulo(STEP), -31326420396634.remainder(STEP))
p(-31326420396634.divmod(STEP))
begin
  phase(5, Rational(0, 1))
rescue ZeroDivisionError => e
  puts e.message
end

# Rational どうしでも、途中の分数は収まらないが、商と余りは収まる
def turns(a, b) = [a.div(b), a % b, a.divmod(b)]

p turns(Rational(-9, 4), Rational(6355210804, 2754072127098260710))
p Rational(-9, 4).remainder(Rational(5, 7)), Rational(9, 4).remainder(-2)
