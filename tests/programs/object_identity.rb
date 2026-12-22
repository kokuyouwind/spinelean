# equal?（docs/decisions/2026-12-22-class-values.md）
class Node
  attr_accessor :succ_node

  def initialize
    @succ_node = nil
  end

  def link(o)
    @succ_node = o
    self
  end
end

a = Node.new
b = Node.new
p a.link(b).equal?(a), a.succ_node.equal?(b), a.equal?(b), b.succ_node.equal?(nil)

def id(x)
  x
end

s = +"abc"
p id(s).equal?(s), s.to_s.equal?(s), s.to_str.equal?(s), s.upcase.equal?(s), s.upcase!.equal?(s), s.dup.equal?(s), (s << "d").equal?(s), s.equal?("other")

xs = [[1], [1]]
p xs[0] == xs[1], xs[0].equal?(xs[1]), xs[0].equal?(xs.first), xs.dup.equal?(xs), xs.dup[0].equal?(xs[0])
p xs.each { |x| x }.equal?(xs), xs.map { |x| x }.equal?(xs), xs.select { true }.equal?(xs), xs.push([2]).equal?(xs)
p xs.to_a.equal?(xs), xs.reverse.equal?(xs), xs.concat([]).equal?(xs)
xs.push(xs)
p xs[3].equal?(xs)

h = { a: 1 }
p h.to_h.equal?(h), h.update({ b: 2 }).equal?(h), h.merge({}).equal?(h), h.each { |k, v| k }.equal?(h)

t = Set[1]
p t.add(2).equal?(t), t.to_set.equal?(t), (t | [3]).equal?(t)

p 1.equal?(1), 1.equal?(2), 1.equal?(1.0), 1.equal?("1"), (2**40).equal?(2**40)
p 2.5.equal?(2.5), 0.0.equal?(0.0), 2.5.equal?(3.5), 1.0e10.equal?(1.0e10)
p nil.equal?(nil), nil.equal?(false), true.equal?(true), :a.equal?(:a), :a.equal?(:b), :a.equal?("a")
p 1.class.equal?(Integer), 1.class.equal?(String), a.class.equal?(b.class)

pr = proc { 1 }
p pr.equal?(pr), pr.to_proc.equal?(pr)
puts "same" if a.equal?(a) && !a.equal?(b)
