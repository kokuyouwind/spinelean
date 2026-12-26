# Enumerable を include したオブジェクトを Set の演算に渡す（docs/decisions/2026-12-27-object-identity.md）
class Steps
  include Enumerable

  def each
    yield 1
    yield 5
    self
  end
end

class Broken
  include Enumerable

  def each
    yield 2
    yield 7
    raise "stop"
  end
end

w = Steps.new
s = Set[1, 2]
p (s | w).to_a, (s + w).to_a, (s & w).to_a, (s - w).to_a, (s ^ w).to_a
p s.intersect?(w), s.disjoint?(w), Set[2].intersect?(w), Set[2].disjoint?(w)
p s.dup.merge(w).to_a, s.dup.subtract(w).to_a
p (s | { 3 => 4 }).to_a
p s.intersect?(Broken.new)
[3, nil, "a", :a, 1.5].each do |x|
  s | x
rescue ArgumentError => e
  puts e.message
end

# 渡すたびに受け手を書き換える each
class Poking
  include Enumerable
  def initialize(*xs, &f)
    @xs = xs
    @f = f
  end

  def each
    @xs.each { |x| @f&.call(x); yield x }
    self
  end
end
t = Set[1, 2, 3]
p t & Poking.new(2, 9, 2, 1) { |x| x == 9 ? t << 9 : t.delete(x - 1) }, t
t = Set[1, 2, 3]
t.replace(Poking.new(4, 5) { |x| t.size })
p t, t.merge(Poking.new(5, 6)), t.subtract(Poking.new(4, 5))
begin
  t.replace(Poking.new(7) { |x| raise "stop" })
rescue => e
  p e.message, t
end
