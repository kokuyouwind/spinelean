f = Fiber.new { Fiber.yield 1; 2 }
p f.resume
p f.resume
