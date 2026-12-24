# 数の演算子が、右辺の coerce を呼ぶ形（docs/decisions/2026-12-24-implicit-conversions-2.md）
class Money
  attr_reader :cents

  def initialize(cents) = @cents = cents
  def coerce(other) = [Money.new(other * 100), self]
  def +(other) = Money.new(@cents + other.cents)
  def -(other) = Money.new(@cents - other.cents)
  def <(other) = @cents < other.cents
  def <=>(other) = @cents <=> other.cents
end

# 数の組に直すもの
class Ten
  def coerce(other) = [other, 10]
end

# 変換を断るもの
class Shy
  def coerce(other) = nil
end

p((3 + Money.new(50)).cents, (3 - Money.new(50)).cents)
p 3 < Money.new(301), 3 <=> Money.new(299)
p 7 + Ten.new, 7.5 * Ten.new, 7 % Ten.new, 2**Ten.new, 6 | Ten.new, 6 & Ten.new, Rational(1, 2) + Ten.new
p 7 > Ten.new, 7 <=> Ten.new, Rational(21, 2) > Ten.new
p [1, 2, 3].map { |x| x * Ten.new }

total = 1
total = total + Ten.new
p total
n = [4, nil][0]
p n&.+(Ten.new)
p 5.coerce(2), Ten.new.coerce(1)

def failing
  p yield
rescue TypeError, ArgumentError, NoMethodError => e
  puts "#{e.class}: #{e.message}"
end

failing { 1 + Shy.new }
failing { 1 < Shy.new }
p 1 <=> Shy.new
