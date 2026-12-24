# Fiber の中の、リテラルの配列の each の値（docs/decisions/2026-12-24-fiber.md）

f = Fiber.new { [[1]].each { |x| x << 2; Fiber.yield 0 } }
p f.resume
p f.resume
