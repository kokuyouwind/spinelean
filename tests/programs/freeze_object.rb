# 凍結したユーザーのクラス・Struct・Data のオブジェクト（docs/decisions/2026-12-22-freeze.md）
class P
  attr_accessor :x
  def initialize(x); @x = x; end
  def up; @x += 1; self; end
end
class Q
  attr_reader :v
  def initialize(v)
    @v = v
    freeze
  end
  def set(v); @v = v; end
  def add(v) = Q.new(@v + v)
end
o = P.new(1)
p o.frozen?
o.up
o.freeze
p o.frozen?, o.x
begin; o.x = 3; rescue FrozenError => e; puts e.class; end
begin; o.up; rescue => e; puts e.class, e.is_a?(RuntimeError); end
p o.x
q = Q.new(5)
p q.frozen?, q.v, q.add(1).v
begin; q.set(1); rescue FrozenError; puts "frozen"; end
p q
S = Struct.new(:a, :b)
D = Data.define(:k)
s = S.new(1, [2]).freeze
p s.frozen?, s, s.a, s == S.new(1, [2]), s.to_a
begin; s.a = 2; rescue FrozenError; puts "frozen"; end
s.b << 3
p s, D.new(1).frozen?
