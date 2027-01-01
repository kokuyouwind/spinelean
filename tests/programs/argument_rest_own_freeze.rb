# 自分で定義する freeze と frozen?（docs/decisions/2027-01-01-argument-rest-stops.md）
class G
  attr_accessor :v
  def initialize(v) = @v = v
  def freeze = (@v.freeze; super)
end
g = G.new([1])
p g.freeze.equal?(g), g.frozen?, g.v.frozen?
begin; g.v = 3; rescue FrozenError => e; p e.class; end
p "a".freeze.frozen?, [1].freeze.frozen?
x = [3, "s", G.new([2])]
x.each { |e| p e.freeze.frozen? }
class A; def freeze = (@a = 1; super); def a = @a; end
class B < A; def freeze = (@b = 1; super(); self); def b = @b; end
class C < A; end
b = B.new.freeze
p b.frozen?, b.a, b.b, C.new.freeze.a, C.new.frozen?
class D; def frozen? = true; def go = frozen?; def fr = freeze; end
p D.new.frozen?, D.new.go, D.new.fr.frozen?, C.new.freeze.frozen?
