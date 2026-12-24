# 組み込みのメソッドと同じ名前の def、クラスの外からの定義、前に開いた本体のメソッドの別名、グローバル変数の別名
# （docs/decisions/2026-12-24-dynamic-definitions.md）
def size(list) = "size #{list.size}"
def call(target, *args) = [:called, target.call(*args)]
def fail(reason) = "failed: #{reason}"

p size([1, 2, 3])
p call(->(a, b) { a + b }, 1, 2)

class Counter
  attr_accessor :count

  def initialize(count) = @count = count
  def report(unit = "times") = "#{@count} #{unit}"
  def check = fail(@count)
end

p Counter.new(2).check

class Meter < Counter
  alias read report
  alias_method "value", "count"
  def report(unit = "m") = "meter #{unit}"
end

class Counter
  alias first_report report
  def report(unit = "again") = "new #{@count} #{unit}"
end

meter = Meter.new(5)
p meter.read, meter.value, meter.report, meter.first_report("km"), Counter.new(1).report, Counter.new(1).first_report

module Naming
  def label(n = 1) = "#{name}#{n}"
end

class Counter
  extend Naming
end

p Counter.label, Meter.label(2)
def Counter.label(n = 3) = "<#{super}>"
p Counter.label, Meter.label(4)

class << Counter
  def build(*counts) = counts.map { |c| new(c) }
  alias make build
end
p Counter.build(1, 2).map(&:count), Meter.make(3).map(&:report)

special = Counter.new(9)
def special.report(unit = "only") = "special #{@count} #{unit}"
p special.report, special.count, Counter.new(8).report

$total = 10
alias $sum $total
$sum += 5
p $total
$total *= 2
p $sum

class Settings
  @name, @level = "main", 3
  base = @level * 2
  LIMIT = base + 1
  def self.show = [@name, @level, LIMIT]
end
p Settings.show
