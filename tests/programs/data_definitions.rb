# Data の initialize の読み方（docs/decisions/2026-12-28-definition-names.md）

Point = Data.define(:x, :y) do
  def initialize(x:, y: x * 10) = super(x: x + 1, y:)

  def plus(other) = with(x: x + other.x, y: y + other.y)
end

p Point.new(1), Point.new(x: 1, y: 2), Point.new(1, 2).plus(Point.new(3))
p Point.new(5).to_h, Point.new(1) == Point.new(1, 10)
begin
  Point.new(1, 2, 3)
rescue ArgumentError => e
  puts e.message
end
