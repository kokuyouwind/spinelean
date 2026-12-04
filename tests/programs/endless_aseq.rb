# 段階85: 終わりのない ArithmeticSequence の next・peek・first(n)（docs/decisions/2026-12-05-endless-aseq.md）
# Spinel は to: なしの step(by: s) を TypeError にする（reports/2026-12-04-step-by-only.md）ので、位置の引数の step(nil, s) で書く

# 終わりのない列の外部イテレータ: 2回 next して、3つ目を peek する
def next_next_peek(a, s)
  e = a.step(nil, s)
  x = e.next
  y = e.next
  z = e.peek
  [x, y, z]
end

# 終わりのない列のはじめの k 個の和
def first_sum(a, s, k)
  a.step(nil, s).first(k).sum
end

p next_next_peek(1, 3)
p next_next_peek(10, -4)
p next_next_peek(0, 1)
p first_sum(1, 2, 5)
p first_sum(-3, 5, 1)
p first_sum(7, -1, 3)
e = 4.step(nil, 2)
p e.next
p e.peek
p e.next
p e.first(2)
p e.next
p 1.step.first(3)
