# coerce を呼ぶ divmod・fdiv などと、ブロックの引数に分かれる to_ary（docs/decisions/2026-12-25-own-names.md）
class Length
  attr_reader :cm

  def initialize(cm) = @cm = cm
  def coerce(other) = [other, @cm]
end

two = Length.new(2)
p 7.divmod(two), 7.fdiv(two), -7.remainder(two), 7.5.div(two), 9.modulo(two)

class Pair
  def initialize(a, b)
    @a = a
    @b = b
  end

  def to_ary = [@a, @b]
end

pairs = [Pair.new(1, [2, 3]), [4, [5, 6]]]
pairs.each { |a, (b, c)| p [a, b, c] }
p pairs.map { |_, b| b }
pairs.each_with_index { |(a, _), i| p a * i }
{ x: Pair.new(8, 9), y: 1 }.each_value { |a, b| p [a, b] }
