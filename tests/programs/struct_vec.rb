# 段階41: Struct の値の仕様（docs/decisions/2026-12-02-struct-retry.md）
Vec = Struct.new(:x, :y) do
  def dot(o)
    x * o.x + y * o.y
  end

  def scale!(k)
    self.x = x * k
    self.y = y * k
    self
  end
end

v = Vec.new(1, 2)
w = Vec.new(3, 4)
puts v.dot(w)
v.scale!(3)
p v
puts v == Vec.new(3, 6)
puts v.dot(v)
