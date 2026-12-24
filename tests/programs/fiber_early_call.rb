# まだ定義していないメソッドを呼ぶ Fiber と、Fiber の中の loop が受け取る StopIteration（docs/decisions/2026-12-25-fiber-control.md）
f = Fiber.new { relay }
begin
  p f.resume
rescue NameError
  puts :missing
end
def relay
  Fiber.yield(7)
end

e = Enumerator.new { |y| raise StopIteration }
f = Fiber.new do
  loop { e.first; Fiber.yield(1) }
  :done
end
p f.resume
