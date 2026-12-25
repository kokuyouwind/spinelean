# Object に足したメソッドより、Comparable・Enumerable のメソッドが先に見つかる（docs/decisions/2026-12-25-time-classes.md）

class Object
  def between?(*xs) = :object
  def sum(*xs) = :object
end

class Weight
  include Comparable
  attr_reader :grams
  def initialize(grams) = @grams = grams
  def <=>(other) = grams <=> other.grams
end

class Bag
  include Enumerable
  def initialize(*xs) = @xs = xs
  def each(&block) = @xs.each(&block)
end

p Weight.new(1).between?(Weight.new(0), Weight.new(2))
p Bag.new(1, 2).sum
p 1.between?(0, 2), [3, 4].sum, nil.sum, :a.between?(:b, :c)
