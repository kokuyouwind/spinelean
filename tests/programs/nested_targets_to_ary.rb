# 入れ子の左辺に、to_ary を持つ値が入る多重代入（docs/decisions/2026-12-29-short-forms.md）
class Pair
  def initialize(a, b) = (@a = a; @b = b)
  def to_ary = [@a, @b]
end
(a, b), c = Pair.new(Pair.new(1, 2), 3)
p a, b, c

r = ((a, b), c = Pair.new([7, 8], 9))
p r.class, a, b, c
x, (y, z) = 0, Pair.new(4, 5)
p x, y, z
