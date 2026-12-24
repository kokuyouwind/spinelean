# 2つの計算が値を渡し合いながら交互に進む（docs/decisions/2026-12-24-fiber.md）
# 仕様の証明: lean/SpinelSem/Specs/FiberInterleave.lean
def interleave(a, b, c)
  log = []
  f = Fiber.new do |x|
    log << x
    y = Fiber.yield(b)
    log << y
    :done
  end
  log << f.resume(a)
  log << f.alive?
  log << f.resume(c)
  log << f.alive?
  log
end

p interleave(1, 2, 3)
p interleave("a", nil, 2.5)
