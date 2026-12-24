# Data に渡す **h と、Symbol でないキー（docs/decisions/2026-12-24-keyword-box.md）
Point = Data.define(:x, :y)

def try
  p yield
rescue ArgumentError, TypeError => e
  puts "#{e.class}: #{e.message}"
end

h = { y: 2, x: 1 }
a = Point.new(**h)
p a
try { Point.new(**{ x: 1 }) }
try { Point.new(**{}) }
try { Point.new(x: 1, **{ y: 2, z: 3 }) }
try { Point.new(**{ "x" => 5, y: 6 }) }
try { a.with(**{ x: 10 }) }
try { a.with(**{}) }
try { a.with("y" => 7) }
try { a.with(y: 5, **{ x: 9 }) }
try { a.with(**{ z: 1 }) }
p a
