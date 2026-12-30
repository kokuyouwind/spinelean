# ほかのスレッドが作った Fiber の resume と transfer、Fiber の中で変える繰り返しの引数（docs/decisions/2026-12-30-block-and-file-stops.md）

def try
  yield
rescue FiberError => e
  e.message
end

f = Fiber.new { Fiber.yield 1; 2 }
f.resume
p Thread.new { try { f.resume } }.value
g = Fiber.new { Thread.new { try { g.transfer } }.value }
p g.resume
r = Fiber.current
p Thread.new { try { r.resume } }.value

c = Fiber.new { 2.times { |i| k = Fiber.new { i += 5; Fiber.yield i; i * 2 }; Fiber.yield k.resume; Fiber.yield k.resume }; :done }
5.times { p c.resume }
