# 数の `==` は、相手のクラスの `==` が返した値を true か false に直す（docs/decisions/2026-12-24-number-case-equality.md）
class Zero
  def ==(other)
    0
  end
end

class Nothing
  def ==(other)
    nil
  end
end

p(1 == Zero.new)
p(1.5 == Zero.new)
p(1 != Zero.new)
p(1 == Nothing.new)
p(1.5 != Nothing.new)

# 左辺が無限大や NaN でも、Complex・Rational と比べられる
inf = 1.0 / 0.0
nan = inf - inf
p(inf == Complex(0, 0))
p(inf === Complex(0, 0))
p(nan != Complex(0, 0))
p(nan === Complex(0, 0))
p(1.5 === Complex(1.5, 0))
p(2 == Complex(2, 1))
p(inf == Rational(1, 2))
p(nan === Rational(1, 2))
