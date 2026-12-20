# Integer・Float のメソッドに Rational・Complex を渡す・複合代入（docs/decisions/2026-12-20-semantics-fixes-0-2-0.md）
p(1 === Rational(1, 1))
p(2 === Rational(1, 2))
p(1.0 === Rational(1, 1))
p(0.5 === Rational(1, 2))
p(7.fdiv(Rational(7, 2)))
p(4.fdiv(Rational(1, 2)))
p(10.div(Rational(3, 1)))
p(10.div(Rational(-3, 1)))
p(-7.div(Rational(2, 3)))
p(2 ** Rational(1, 2))
p(3 ** Rational(2, 3))
p(2.0 ** Rational(1, 2))
p(0.5 + Rational(1, 2))
p(0.75 > Rational(1, 2))
t = Rational(0, 1)
t += Rational(1, 2)
p t
t -= Rational(1, 4)
p t
t *= 3
p t
t /= Rational(3, 2)
p t
cx = [Complex(1, 1)]
z = Complex(0, 0)
z += cx[0]
p z
z *= cx[0]
p z
begin
  10.div(Rational(0, 1))
rescue ZeroDivisionError => e
  p e.message
end
