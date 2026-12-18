# Math.hypot・Math.atan2（docs/decisions/2026-12-18-math-hypot-atan2.md）
p Math.hypot(3, 4)
p Math.hypot(2.0, 4)
p Math.hypot(-5, 12.0)
p Math.hypot(0, 0)
p Math.hypot(Float::INFINITY, Float::NAN)
p Math.hypot(Float::NAN, 1)
p Math.atan2(1, 1)
p Math.atan2(-1, 1)
p Math.atan2(1, -1)
p Math.atan2(0.0, 0.0)
p Math.atan2(-0.0, 0.0)
p Math.atan2(0.0, -0.0)
p Math.atan2(-0.0, -0.0)
p Math.atan2(0.0, -1)
p Math.atan2(-0.0, -1)
p Math.atan2(3, 0)
p Math.atan2(-3, 0)
p Math.atan2(Float::INFINITY, Float::INFINITY)
p Math.atan2(-Float::INFINITY, -Float::INFINITY)
p Math.atan2(1, Float::INFINITY)
p Math.atan2(-1, -Float::INFINITY)
p Math.atan2(Float::INFINITY, 3)
p Math.atan2(Float::NAN, 1)
begin
  Math.hypot(nil, "a")
rescue TypeError => e
  p e.message
end
begin
  Math.atan2(nil, "a")
rescue TypeError => e
  p e.message
end
