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
