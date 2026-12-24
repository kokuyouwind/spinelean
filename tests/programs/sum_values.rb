# 数でない値の sum と、誤差を直す sum（docs/decisions/2026-12-24-value-ops.md）
p [[1], [2, 3], []].sum([])
p %w[a b c].sum("")
p [Rational(1, 2), Rational(1, 3)].sum, [1, 2].sum(Rational(1, 2))
p [Rational(7, 2), 0.1, 0.2, 0.3].sum
p [0.1, 0.2, 0.3].sum { |x| x * 10 }
p({ a: 1, b: 2 }.sum([]) { |k, v| [k] * v })
p (1..3).sum(0.5), (2..1).sum(-0.0)
begin
  [1, "a"].sum("")
rescue TypeError => e
  puts e.message
end
