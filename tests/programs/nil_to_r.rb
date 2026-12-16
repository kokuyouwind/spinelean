# nil の to_r・rationalize・to_c（docs/decisions/2026-12-16-struct-string-more.md）
p nil.to_r
p nil.rationalize
p nil.to_c
p nil.to_r + 1
p nil.to_c == 0
x = nil
p x.to_r.numerator, x.to_r.denominator
