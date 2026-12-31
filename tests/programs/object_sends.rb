# send で呼ぶ Object のメソッドと、写しのフック（docs/decisions/2026-12-31-class-value-send.md）
class Plain; end
class Equal
  def ==(o) = $asked += 1
end
class Kept
  attr_accessor :v
  def initialize(v) = @v = v
  def initialize_copy(o) = @v = o.v + [:copy]
end
class Cloned < Kept
  def initialize_clone(o) = @v = [:clone]
end
Pair = Struct.new(:p, :q)

$asked = 0
def top(a = 1) = [:top, a]

def try
  yield
rescue NoMethodError, ArgumentError, TypeError => e
  [e.class, e.message]
end

a, b = Plain.new, Equal.new
p a.send(:==, a), a.send(:==, 3), a.send(:eql?, a), a.send(:===, 3), a.send(:<=>, a), a.send(:<=>, 3)
# `<=>` と `===` は、同じオブジェクトでなければ自作の `==` を呼ぶ
p b.send(:<=>, b), $asked, b.send(:<=>, a), $asked, b.send(:===, a), $asked
p a.send(:is_a?, Plain), a.instance_of?(Object), a.send(:instance_of?, Plain)
p a.send(:top), a.send(:top, 2), try { a.public_send(:top) }, try { 5.send(:nope) }

%i[dup clone].each do |m|
  k, c = Kept.new([1]).freeze, Cloned.new([2])
  p k.dup.v, k.v, c.send(m).v, c.v
end
s = Pair.new([1], 2)
t = s.send(:dup)
t.p << 3
t.q = 4
p s, t
