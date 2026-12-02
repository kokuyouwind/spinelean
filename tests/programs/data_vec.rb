# 段階42: Data と module の include の仕様（docs/decisions/2026-12-02-data-module.md）
module Taxicab
  def norm1
    x.abs + y.abs
  end
end

Vec2 = Data.define(:x, :y) do
  include Taxicab

  def add(o)
    Vec2.new(x + o.x, y + o.y)
  end
end

a = Vec2.new(3, -4)
b = a.with(y: 2)
puts a.norm1
c = a.add(b)
p c
puts c.norm1
p b.to_h
puts a == Vec2.new(x: 3, y: -4)
