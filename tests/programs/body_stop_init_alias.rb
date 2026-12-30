# `alias reset initialize` は private で、`public :reset` で見えるようになる（docs/decisions/2026-12-30-class-body-stops.md）

class Counter
  attr_reader :n

  def initialize(n = 5) = @n = n
  alias reset initialize
  public :reset
end

class Closed
  attr_reader :n

  def initialize(n = 5) = @n = n
  alias reset initialize
  def again(n) = (reset(n); self)
end

c = Counter.new(1)
p c.n
c.reset
p c.n
c.reset(9)
p c.n
d = Closed.new(1)
p d.again(3).n
begin
  d.reset(4)
rescue NoMethodError => e
  puts e.message
end
p d.n
