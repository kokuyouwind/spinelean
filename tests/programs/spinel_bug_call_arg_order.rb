# spinel-bug: reports/2026-11-29-call-argument-evaluation-order.md
# Ruby は引数を左から評価するので、g(0) の ZeroDivisionError が先に起きる（CRuby も Lean の両モードもそう）。
# Spinel は生成した C の関数引数の評価順（未規定）に任せていて、右の x + 1 の RangeError が先に出る。
def f(a, b)
  0
end

def g(z)
  5 % z
end

x = 9223372036854775807
puts f(g(0), x + 1)
