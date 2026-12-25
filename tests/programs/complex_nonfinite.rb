# 無限大や NaN の部分を持つ Complex（docs/decisions/2026-12-24-rational-operands.md）
inf = Float::INFINITY
z = Complex(1, inf)
p z, z.to_s, z.abs, z.finite?, z.infinite?
w = Complex(Float::NAN, -inf)
p w, w.abs, w.finite?, w.infinite?, -w
p z + Complex(2, 3), z - 1, z * 2
p Complex(1, 2).infinite?, Complex(1.5, 2).finite?
