# `Fiber.new { … Fiber.yield … }`（docs/decisions/2026-12-24-fiber.md）
fib = Fiber.new do
  a, b = 0, 1
  loop do
    Fiber.yield a
    a, b = b, a + b
  end
end
p Array.new(10) { fib.resume }

# resume の引数は、1度目はブロックの引数に、2度目からは Fiber.yield の値になる
f = Fiber.new do |x|
  y = Fiber.yield(x + 1)
  z = Fiber.yield(y * 2)
  [x, y, z]
end
p f.resume(1), f.resume(10), f.alive?
p f.resume(:last), f.alive?
begin
  f.resume
rescue FiberError => e
  puts "#{e.class}: #{e.message}"
end

# くり返しと分岐の中
class Numbers
  def initialize(xs) = @xs = xs

  def evens
    Fiber.new do
      found = 0
      @xs.each do |x|
        next if x.odd?
        break if x > 10

        found += 1
        Fiber.yield x
      end
      3.times { |i| Fiber.yield(-i) if i != 1 }
      found
    end
  end
end
g = Numbers.new([1, 2, 4, 7, 8, 12, 6]).evens
while g.alive?
  p g.resume
end

# begin・ensure の中
h = Fiber.new do
  tries = 0
  begin
    tries += 1
    Fiber.yield tries
    raise ArgumentError, "try #{tries}" if tries < 3

    puts "ok"
  rescue ArgumentError => e
    puts e.message
    retry
  ensure
    Fiber.yield :cleanup
    puts "done"
  end
  tries
end
p h.resume while h.alive?

# 中の例外は resume した側に届き、Fiber は終わる
bad = Fiber.new do
  Fiber.yield 1
  raise "boom"
end
p bad.resume
begin
  bad.resume
rescue => e
  p e.message, bad.alive?
end

# 自分自身を続きから動かすことはできない
self_ref = nil
self_ref = Fiber.new { self_ref.resume }
begin
  self_ref.resume
rescue FiberError => e
  p e.message
end
p f.is_a?(Fiber), f.class

# 大きい Range も、止まったところまでしか進まない
big = Fiber.new { (1..1_000_000_000).each { |i| Fiber.yield i * i } }
p big.resume, big.resume
