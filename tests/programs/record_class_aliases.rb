# Struct・Data のクラスの `[]`・`new` の別名（docs/decisions/2026-12-29-definition-rest.md）
Point = Struct.new(:x, :y)
class << Point
  alias build []
  alias_method :made, :new
  def [](x, y = 0) = build(x * 10, y)
  def origin = build(0, 0)
end
p Point.build(1, 2), Point[3], Point.made(4), Point.origin
a = Point.build(1, 2)
a.x += 5
puts a, a.inspect, a.x

Coin = Data.define(:value)
class << Coin
  alias saved []
  private :[]
end
p Coin.saved(5), Coin.saved(5).value
begin
  Coin[5]
rescue NoMethodError => e
  puts e.message
end
