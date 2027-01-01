# 自作の to_set に引数を渡す形（組み込みの値の to_set の引数とは別。docs/decisions/2027-01-01-object-show-order-keys.md）
class Box
  def initialize(v) = @v = v
  def to_set(k) = [@v, k]
end
def t(x, *a) = x.to_set(2)
p t(Box.new(1)), Box.new(3).to_set(:q)
b = Box.new(4)
p b.to_set(7)
begin
  5.to_set(1)
rescue NoMethodError => e
  p e.message
end
