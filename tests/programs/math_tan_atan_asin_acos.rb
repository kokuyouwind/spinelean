# Math.tan・atan・asin・acos（docs/decisions/2026-12-21-math-tan-atan-asin-acos.md）
p Math.tan(1)
p Math.tan(2.0)
p Math.tan(-0.75)
p Math.tan(100)
p Math.tan(0.0)
p Math.tan(-0.0)
p Math.tan(Float::INFINITY)
p Math.tan(Float::NAN)
p Math.atan(3)
p Math.atan(-0.75)
p Math.atan(1.0e20)
p Math.atan(0.0)
p Math.atan(-0.0)
p Math.atan(Float::INFINITY)
p Math.atan(-Float::INFINITY)
p Math.atan(Float::NAN)
p Math.asin(-0.1)
p Math.asin(0.75)
p Math.asin(1)
p Math.asin(-1)
p Math.asin(-0.0)
p Math.asin(Float::NAN)
p Math.acos(0.6)
p Math.acos(-0.3)
p Math.acos(1)
p Math.acos(-1.0)
p Math.acos(0)
p Math.acos(-0.0)
p Math.acos(Float::NAN)
begin
  Math.asin(1.5)
rescue Math::DomainError => e
  p e.message
end
begin
  Math.acos(-Float::INFINITY)
rescue Math::DomainError => e
  p e.message
end
begin
  Math.atan(nil)
rescue TypeError => e
  p e.message
end
x = 0.6
p Math.sin(Math.asin(x)) <= 1.0
p Math.tan(Math.atan(5)) > 0
