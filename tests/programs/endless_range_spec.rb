# 段階99: 1..2.5 のブロックなしの sum と端のない Range の仕様の例（lean/SpinelSem/Specs/EndlessRangeSpec.lean）

# 1 から b（Float）までの Integer の和（ブロックなしの sum。1..4.5 は 1 から 4）
def tri(b)
  (1..b).sum
end

# 点数の評価（端のない範囲のパターン）
def grade(n)
  case n
  when ..59 then "F"
  when 60...80 then "B"
  when 80.. then "A"
  end
end

# a から n 個の Integer（終わりのない Range の first(n)）
def from(a, n)
  (a..).first(n)
end

p tri(4.5)
p tri(4.0)
p tri(0.5)
p tri(-3.5)
p grade(95)
p grade(80)
p grade(79)
p grade(60)
p grade(59)
p grade(-1)
p from(3, 4)
p from(-2, 3)
p from(5, 0)
