# ブロックつきの sum が、足せない値の後で抜けるとき（docs/decisions/2026-12-24-binary-keys-symbols.md）
def m(a) = a.sum { |x| raise ArgumentError, "no" if x > 3; x }
p([3, 1].sum { |x| break 8 if x == 1; x })
p((1..4).sum { |x| break x * 10 if x == 3; x + 0.5 })
p({ a: 1, b: 2 }.sum { |k, v| break 9 if v == 2; v })
p({ a: 1, b: 2 }.sum { |e| e[1] * 1.5 })
p m([1, 2])
begin
  m([1, 5, 2])
rescue ArgumentError => e
  p e.message
end
