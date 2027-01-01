# オブジェクトや書き換えた String の Range から作った Enumerator の表示（docs/decisions/2027-01-01-object-show-order-keys.md）
class V
  include Comparable
  attr_reader :n
  def initialize(n) = @n = n
  def succ = V.new(n + 1)
  def <=>(o) = n <=> o.n
  def +(k) = V.new(n + k)
  def inspect = "V#{n}"
end
r = V.new(1)..V.new(4)
p r.each, r.step(2), r % 2
puts r.each.inspect, "#{r.step(2).inspect}"
p r.each.with_index(1), r.step(2).each_slice(2)
p [r.each], { a: r.step(1) }
p r.each.to_a, r.step(2).to_a, r.each.next
s = r.step(3)
p s.next, s, s.size
a = +"a"
q = (a..+"d")
a << ""
p q.each, q.step(2), q % 2, q.reverse_each, q.each.with_index
p q.step(2).to_a, q.each.to_a
p q % 0, q.step(1.5), (a..) % 2, (a..).step(2)
def w(x) = x.each.inspect
p w(q), w(r), w(1..3)
p (r % 2).class
def jn(x) = (x.join("-") rescue $!.message)
p jn([1, 2].each), jn([1, 2])
