# だれも投げない catch の中の Fiber.yield と、catch のブロックを抜ける next・break
f = Fiber.new do
  xs = []
  3.times do |i|
    xs << catch(:inner) { a = Fiber.yield(i); next :two if a == 2; Fiber.yield(a.to_s); a }
  end
  xs
end
9.times { |i| break unless f.alive?; p f.resume(i) }
