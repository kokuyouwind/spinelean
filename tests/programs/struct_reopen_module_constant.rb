# A Struct reopened to include a module that has a constant, beside a nested class

module Steps
  SIZE = 5
  def steps = [SIZE, 1]
end

module Outer
  class Inner
    def z = 1
  end
end

Pair = Struct.new(:first, :second)
class Pair
  include Steps
  def full = SIZE
end
pair = Pair.new(1, 2)
p pair.steps, pair.full, Outer::Inner.new.z
