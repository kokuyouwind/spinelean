# method_missing のあるクラスと同じファイルで、instance_exec が2つの値を渡す（docs/decisions/2026-12-30-reopen-and-conversion-stops.md）

class Settings
  def initialize = @table = { color: "red" }

  def method_missing(name, *args) = @table.key?(name) ? @table[name] : super
  def respond_to_missing?(name, include_private = false) = @table.key?(name) || super
end

class Counter
  attr_reader :n

  def initialize(n) = @n = n
end

p Settings.new.color
c = Counter.new(3)
p c.instance_exec(1, 2) { |a, b| 100 + a * b + n }
p c.instance_exec([4, 5]) { |a, b| a * b + n }
p c.instance_exec(6) { |a| a + n }
