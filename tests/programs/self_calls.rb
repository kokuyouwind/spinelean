# `__method__`・`fail`・`pp`・省いた self・組み込みのクラスの別名（docs/decisions/2026-12-28-late-calls.md）
class Step
  def initialize(n) = @n = n

  def run(x)
    fail ArgumentError, "#{__method__}: #{x}" if x > @n
    x
  end
  alias go run

  def same?(other) = equal?(other)
  def label = "<#{inspect}>"
  def inspect = "step #{@n}"
  def peek = [nil?, frozen?, instance_variable_get(:@n), __callee__]
  define_method(:made) { __method__ }
end

class Quiet < Step
  def inspect = "quiet"
end

def shield
  yield
rescue => e
  puts "#{e.class}: #{e.message}"
end

s = Step.new(2)
p s.run(1), s.made, s.peek, s.same?(s), s.same?(Step.new(2))
puts s.label, Quiet.new(1).label
shield { s.run(3) }
shield { s.go(4) }
shield { fail "plain" }
shield do
  raise "first"
rescue
  fail
end
p __method__
[1, 2].each { |x| p __method__ }

Table = Hash
t = Table.new(0)
t[:a] += 1
x = pp(t)
puts x.equal?(t)
pp 1, "two", [3.0, nil], { "k" => :v, w: [true] }
pp(*[4, [5]])
p pp
