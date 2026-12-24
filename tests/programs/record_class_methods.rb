# Struct・Data で作ったクラスの、クラス自身のメソッド（docs/decisions/2026-12-24-record-class-methods.md）。

Point = Struct.new(:x, :y) do
  def self.origin = new(0, 0)

  def self.diagonal(n)
    q = self.origin
    q.x = n
    q.y = n
    q
  end

  def mirrored = self.class.diagonal(x + y)
end

p Point.origin, Point.diagonal(3), Point.new(1, 2).mirrored
p Point.origin.equal?(Point.origin)

# 外に書く形、`class << self`、Data
Span = Data.define(:from, :to)
def Span.of(n, width = 1) = new(from: n, to: n + width)

class Span
  class << self
    def unit = of(0)
    def names = members.map { |m| m.to_s }
  end

  def width = to - from
end

p Span.of(3), Span.of(3, 4).width, Span.unit, Span.names

class Label < Struct.new(:text)
  def self.quoted(s) = [name, new("'#{s}'").text]
  def self.itself_too = self
end

p Label.quoted("a"), Label.itself_too == Label

# クラスの値から呼ぶ。ふつうのクラスの同じ名前のメソッドと呼び分ける
class Origin
  def self.origin = :plain
end

[Point, Origin].each { |k| p k.origin }
k = Point
p k.diagonal(2)

begin
  Point.diagonal
rescue ArgumentError => e
  p e.message
end
