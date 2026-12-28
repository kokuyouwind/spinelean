# 組み込みのクラスの関数と同じ名前の、キーワードを取る def があるとき、`Math.sqrt(4, **h)` の行き先は組み込みのまま
class Shape
  def self.sqrt(n, **k) = [:shape, n, k]
end

class Ruler
  def sqrt(a, b: 1) = [a, b]
end

def root(k, n, h) = k.sqrt(n, **h)

p Math.sqrt(16, **{})
p Math.sqrt(25, **{})
p root(Shape, 4, { a: 1 })
p root(Shape, 5, {})
p Shape.sqrt(9, z: 2)
p Ruler.new.sqrt(3, b: 4)
