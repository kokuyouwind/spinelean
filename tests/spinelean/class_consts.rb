# クラスの定数・クラスの関数・private・Array.new のうち、spinelean の Ruby の外の形（bin/spinelean check の説明の確認）
class Base
  LIMIT = 3
  K = Base.new

  def self.make = 1
  def self.make = 2
  def self.new = 3
  def self.grow(&blk) = blk
  def self.size = @size
end

class Child < Base
  def over = LIMIT
end

class Box
  N = Box.twice(2)

  def self.twice(x) = x * 2

  private

  def secret = 1
  attr_reader :r
  attr_writer :w
  attr_accessor :a
end

def run
  x = 1
  Box.new.secret
  Array.new(2, x + 1)
  Array.new(1, 2, 3)
  b = Box.new
  [b].flat_map(&:secret)
  b.r
  b.w = 1
  b.a
  b.a += 1
  Array.new(3) { |i| i * 10 }
  Array.new(3, &:itself)
end
