# `Hash#rehash` と、値の等しさで比べられないキーを含む values_at・slice・except・fetch_values
# （docs/decisions/2027-01-01-object-show-order-keys.md）
class E
  attr_accessor :n
  def initialize(n) = @n = n
  def eql?(o) = o.is_a?(E) && n == o.n
  def hash = n.hash
  def inspect = "E#{n}"
end
S = Struct.new(:a)

k = [1]
h = { k => :a, [2] => :b, 3 => :c }
k << 9
p h[[1, 9]], h[k]
p h.rehash.equal?(h), h[[1, 9]], h[k], h[[2]], h
x = E.new(1)
y = E.new(2)
g = { x => :x, y => :y }
y.n = 1
p g.size, g.rehash.size, g[E.new(1)], g
q = { [1] => 1, { a: 2 } => 2, S.new(3) => 3, E.new(4) => 4, 1..2 => 5 }
p q.values_at([1], { a: 2 }, [0])
p q.slice([1], 1..2, :no), q.except([1], { a: 2 }).size
p q.fetch_values([1], 1..2)
begin
  q.fetch_values([7])
rescue KeyError => e
  puts e.message
end
