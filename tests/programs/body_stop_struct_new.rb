# Struct のクラスの `def self.new` の中の allocate（docs/decisions/2026-12-30-class-body-stops.md）

Pt = Struct.new(:x, :y)
class Pt
  def self.new(*a)
    o = allocate
    o.x = a.size
    o
  end
end

p Pt.new
p Pt.new(5, 6).to_a
p Pt.new.is_a?(Pt), Pt.members
