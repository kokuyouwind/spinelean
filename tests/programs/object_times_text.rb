# `to_s` を持つオブジェクトの配列の `*`（docs/decisions/2027-01-01-object-show-order-keys.md）
class J
  def initialize(v) = @v = v
  def to_s = "J#{@v}"
end
p [J.new(1), J.new(2)] * ",", [J.new(1), [J.new(2), nil]] * "-"
p "ab" * 2, [1, 2] * 2
def rep(x, y) = x * y
p rep([J.new(3)], 2).size, rep(3, 4)
