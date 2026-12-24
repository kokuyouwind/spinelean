# 値にしたクラスの `k.new { … }` と、`Class.new { … }`（docs/decisions/2026-12-24-builtin-blocks.md）
class Meter
  attr_reader :value

  def initialize(start = 1)
    @value = block_given? ? yield(start) : start
  end

  def self.doubled = new(4) { |x| x * 2 }

  def label = "meter #{value}"
end

class Gauge < Meter
  def initialize(start = 5)
    super
    puts "gauge #{start}"
  end

  def label = "gauge #{value}"
end

[Meter, Gauge].each do |kind|
  puts kind.new { |x| x + 10 }.label
  puts kind.new(3) { |x| x * x }.label
end
puts Meter.doubled.label
p [Meter, 1][0].new(2) { |x| break :left if x == 2; x }

Tall = Class.new(Meter) do
  def label = "tall #{value}"
  def self.pair = [new(1), new(2)]
end
Tall.pair.each { |m| puts m.label }

wide = Class.new(Meter) { def label = [:wide, super] }
p wide.new(6).label
p wide.new(6).is_a?(Meter)
