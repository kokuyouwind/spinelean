# 段階6（Float）の目標プログラム: ニュートン法で平方根を求める（n 回くり返す）。
# 定理は lean/SpinelSem/Specs/NewtonSqrt.lean（くり返しは IEEE の四則演算の列とちょうど同じ、など）。
def sqrt_newton(a, n)
  x = a
  i = 0
  while i < n
    x = (x + a / x) / 2.0
    i = i + 1
  end
  x
end

puts sqrt_newton(9.0, 6)
puts sqrt_newton(2.0, 6)
puts sqrt_newton(2.0, 6) * sqrt_newton(2.0, 6)
puts sqrt_newton(2.0, 6) < 1.4142135623730951
