class Counter
  def initialize(n) = @n = n
  def up(k) = @n + k
  def down(k) = @n - k
end

def move(counter, way, k) = counter.send(way, k)

c = Counter.new(10)
%i[up down].each { |way| p move(c, way, 3) }
p move(c, "up", 5)
