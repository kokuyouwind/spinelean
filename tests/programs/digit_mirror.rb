# 値を2つ渡す each。2桁の数と、桁を入れ替えた数の和は、11 で割り切れる
class Digits
  include Enumerable
  def initialize(a, b)
    @a = a
    @b = b
  end

  def each
    yield @a, @b
    yield @b, @a
  end
end

def mirrored(a, b)
  sum = 0
  Digits.new(a, b).each { |x, y| sum += 10 * x + y }
  sum
end

p mirrored(4, 7)
p Digits.new(4, 7).to_a
p Digits.new(4, 7).map { |x| x }
