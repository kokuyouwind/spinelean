# Set に渡した Enumerable の each が、受け手の Set を書き換える（docs/decisions/2026-12-27-object-identity.md）
require "set"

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

# CRuby と Spinel で、each が渡すたびに見るか、先に全部を集めるかが違う
class Quiet
  include Enumerable
  def each = yield(1)
  def to_a = [9]
  def any?(*) = false
end
p Set[0] | Quiet.new, Set[0, 1] & Quiet.new, Set[0].merge(Quiet.new), Set[1, 2] - Quiet.new, Set[1, 2] ^ Quiet.new
t = Set[1, 2, 3]
p t | Poking.new(4, 3) { |x| t.delete(1) }, t
t = Set[1, 2, 3]
p t - Poking.new(2) { |x| t << 5 }, t
t = Set[[1]]
p t | Poking.new([1]) { |x| t.compare_by_identity }
p Set[5].intersect?(1..), Set[5].disjoint?(1..)
