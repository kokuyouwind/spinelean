# Hash にも自作のクラスの値にも、何行かのブロックを付けて merge を呼ぶ
class Parts
  def initialize(h) = @h = h
  def merge(other, &block) = Parts.new(@h.merge(other, &block))
  def to_h = @h
end

[{ a: 1, b: 2 }, Parts.new({ a: 5, c: 1 })].each do |parts|
  total = parts.merge({ a: 3, b: 4 }) do |key, old, new|
    # a だけを足す
    next new unless key == :a

    old + new
  end
  p total.to_h
end
