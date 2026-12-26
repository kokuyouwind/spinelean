# クラスの値の、ブロックつきの呼び出し・new・[]・members（docs/decisions/2026-12-25-class-value-calls.md）
class Tray
  attr_reader :items

  def initialize(size, &fill)
    @items = []
    size.times { |i| @items << i }
    @items = @items.map { |i| fill.call(i) } if fill
  end

  def self.each_slot(n)
    n.times { |i| yield i }
    :slots
  end

  def self.keep(*xs, &blk) = blk ? blk.call(xs.size) : xs
end

class Deep < Tray
  def self.each_slot(n) = yield(n * 100)
end

def tried
  yield
rescue ArgumentError, TypeError, NoMethodError => e
  puts "#{e.class}: #{e.message}"
end

[Tray, Deep].each do |k|
  p k.each_slot(2) { |i| puts i }
  p k.each_slot(3) { |i| break [:out, i] }
  p k.keep(1, 2), k.keep(1, 2) { |n| n + 1 }
  double = proc { |i| i * 2 }
  p k.new(3, &double).items, k.new(2).items
  p k.frozen?
end

[Array, Hash].each { |k| p k[1, 2], k[[[:a, 1], [:b, 2]]] }
[Array, StandardError].each do |k|
  tried { p k.new(1, 2, 3) }
end
p Array.then { |k| k.new(2, :x) }
source = { a: 1 }
source.default = 5
[Hash].each do |k|
  copy = k[source]
  copy[:b] = 2
  p source, copy, copy[:none]
  tried { k[1, 2, 3] }
end
