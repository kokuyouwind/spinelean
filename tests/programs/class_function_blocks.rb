# 同じ名前のインスタンスメソッドがある、クラスの関数の &b（docs/decisions/2026-12-24-keyword-box.md）
class Meter
  def self.read(x, step = 1, &b) = b ? b.call(x + step) : [x, step]
  def read(x) = self.class.read(x) { |v| v * 2 }
  def self.twice(x, &b) = read(read(x, &b), &b)
end

class Quiet < Meter
  def self.read(x, step = 1) = [:quiet, x, step]
end

module Gauge
  def self.read(x) = block_given? ? yield(x) : :none
end

p Meter.read(1), Meter.read(1, 5), Meter.read(1) { |v| v + 100 }
p Meter.new.read(3), Quiet.read(4) { |v| v }, Quiet.new.read(5)
p Meter.twice(1) { |v| v * 3 }
p Gauge.read(1), Gauge.read(2) { |v| -v }

handlers = [proc { |v| [v] }, nil, 3]
handlers.each do |f|
  p Meter.read(9, &f)
rescue TypeError => e
  puts e.message
end
