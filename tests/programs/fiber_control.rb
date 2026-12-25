# Fiber.current・storage・Fiber#raise・kill・transfer と、本体から呼ぶメソッドの中の Fiber.yield
root = Fiber.current
p Fiber.current.equal?(root), root.alive?

Fiber[:user] = "a"
f = Fiber.new do
  Fiber[:user] = "b"
  Fiber.yield Fiber[:user]
  Fiber.current.alive?
end
p f.resume, Fiber[:user], f.resume

class Worker
  def initialize(name)
    @name = name
    @done = 0
    @fiber = Fiber.new { run; :finished }
  end

  def run
    while @done < 2
      wait(@done * 10)
      @done += 1
    end
  end

  def wait(n)
    t = n + 1
    Fiber.yield [@name, t]
  end

  def step = @fiber.resume
end
a = Worker.new(:a)
b = Worker.new(:b)
3.times { p a.step, b.step }

g = Fiber.new do
  begin
    Fiber.yield 1
  rescue ArgumentError => e
    p e.message
    Fiber.yield 2
  ensure
    puts "cleanup"
  end
  3
end
p g.resume
p g.raise(ArgumentError, "stop")
p g.resume, g.alive?

k = Fiber.new do
  begin
    Fiber.yield 1
  ensure
    puts "killed"
  end
end
k.resume
k.kill
p k.alive?

ping = Fiber.new { |x| y = root.transfer(x + 1); y * 2 }
p ping.transfer(1), ping.transfer(20), ping.alive?

def fail_with
  yield
rescue FiberError => e
  puts e.message
end
fail_with { f.resume }
fail_with { ping.transfer }
fail_with { root.resume }
fail_with { Fiber.yield 1 }
