# Struct・Data の deconstruct_keys と、Hash のパターン（docs/decisions/2026-12-24-heap-objects.md）
S = Struct.new(:x, :y, :z)
s = S.new(1, 2, 3)
p s.deconstruct_keys([:x]), s.deconstruct_keys(nil), s.deconstruct_keys(["y", "x"]), s.deconstruct_keys([0, -1, 7])
p s.deconstruct_keys([:x, :nope, :y]), s.deconstruct_keys([:x, :y, :z, :w]), s.deconstruct_keys([])
begin
  s.deconstruct_keys(1)
rescue TypeError => e
  puts e.message
end

T = Struct.new(:q) do
  def twice = q * 2
end
p((T.new(3) in { q: 3 }), T.new(3).twice)

class Point < Data.define(:a, :b)
  def sum = a + b
end

def area(v)
  case v
  in { a:, b: } then [a, b]
  in { x: Integer => w, **rest } then [w, rest]
  in [n, *] then n
  end
end
p area(Point.new(1, 2)), area(s), area(T.new(8)), area({ x: 1, k: 2 })
D = Data.define(:x)
case D.new(6)
in [n] then p n
end
begin
  D.new(1).deconstruct_keys([1])
rescue TypeError => e
  puts e.message
end
