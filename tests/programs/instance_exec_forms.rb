# instance_exec・instance_eval: ブロックの中の self を受け手に替える
class Counter
  attr_reader :n

  def initialize(n)
    @n = n
  end

  def add(k)
    @n += k
  end

  def twice = @n * 2
end

class Recorder
  def initialize
    @lines = []
  end

  def line(s)
    @lines << s
  end

  def size = @lines.size

  def record(&block)
    instance_exec(self, &block)
    @lines.join("/")
  end
end

def configure(target, &block)
  target.instance_eval(&block)
  target
end

c = Counter.new(3)
p c.instance_exec(4) { |k| @n + k + twice }
p c.instance_eval { @n += 1; twice }
p c.n
c.instance_exec(10) { |k| add(k) }
p c.n

base = 100
p c.instance_exec(1, 2) { |a, b| base + a * b + n }

puts Recorder.new.record { |r| line("a"); line("b"); r.line(size.to_s) }

d = configure(Counter.new(1)) { add(5); add(twice) }
p d.n

step = proc { |k| @n += k }
[c, d].each { |x| x.instance_exec(1000, &step) }
p c.n, d.n

p 5.instance_exec(2) { |k| self * k }
p "abc".instance_eval { size + upcase.size }
p [3, 1, 2].instance_eval { sort + [size] }

nested = c.instance_exec do
  inner = Counter.new(7)
  [n, inner.instance_exec { n }, n]
end
p nested

begin
  c.instance_exec { raise ArgumentError, "bad #{n}" }
rescue ArgumentError => e
  puts e.message
end
