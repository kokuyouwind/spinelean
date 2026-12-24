# まとめて読めるようにした小さな書き方（docs/decisions/2026-12-25-small-forms.md）
class Point
  attr_writer :z
  def initialize(x)
    @y = x + 1
    @x = x
    @note = "n" if x > 1
  end
end
p Point.new(1).instance_variables, Point.new(2).instance_variables
q = Point.new(1)
q.z = 3
p q.instance_variables, q.instance_variables.size

name = nil
p name&.upcase&.reverse
name = "ab"
p name&.upcase&.sub("A", "a")

tries = 0
[1, 2].each do |x|
  tries += 1
  redo if tries == 1
  p [x, tries]
end

n = 0
ticks = loop
got = ticks.each { n += 1; break n if n > 3 }
p got

s = +"hello"
s.bytesplice(0, 2, "J")
p s, "a\tb".dump.undump, Range.new(1, 3, true).to_a, Hash([]), Hash(nil)
p Comparable === 3, Enumerable === 3, [3, 1, 3].group_by(&:itself), [1].chain([2, 3]).to_a, 1.5r

lo = +"b"
r = "a".clamp(lo, "d")
r << "!"
p lo, r.equal?(lo)

begin
  raise NotImplementedError, "later"
rescue ScriptError => e
  p e, e.is_a?(StandardError)
end
