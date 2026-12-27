# 変数に入れたクラスへの method_defined?（docs/decisions/2026-12-27-reflection-calls.md）
class Shape
  def area = 0
  def name = "shape"
end

class Square < Shape
  attr_reader :side

  def initialize(side) = @side = side
  def area = side * side
end

[Shape, Square].each { |k| p k.method_defined?(:area), k.method_defined?(:side), k.method_defined?(:color), k.private_method_defined?(:initialize) }

# 開き直した後は、答えが変わる
class Shape
  def color = "red"
end

[Shape, Square].each { |k| p k.method_defined?(:color), k.method_defined?("side") }
