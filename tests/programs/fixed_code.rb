# 文面だけから結果が決まる書き方: defined?・Proc.new(&b)・def C.f・/o（docs/decisions/2026-12-25-fixed-code.md）
class Meter
  def initialize(v) = @v = v
  def add(k = 1) = Meter.new(@v + k)
  def parts = [defined?(@v), defined?(@w), defined?(add), defined?(zork)]
end

def limit = defined?(LIMIT) ? LIMIT : 10

p limit
LIMIT = 3 unless defined?(LIMIT)
p limit

p defined?(Meter), defined?(Nowhere), defined?(puts), defined?(nil), defined?(limit = 1), defined?(1 + 1)
p Meter.new(2).parts
p defined?(Meter.new(1).add.add), defined?(Meter.new(1).add.zork)

def given = defined?(yield)
p given, given {}

def keep(&b) = Proc.new(&b)
twice = keep { |x| (x || 0) * 2 }
p twice.call(5), twice.call

class Meter
  def Meter.zero = new(0)
end
p Meter.zero.parts[0]

[1, 2].each { |k| p "a1b2".sub(/#{k}/o, "-") }
