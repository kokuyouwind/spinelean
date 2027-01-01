# 入れ子の `eql?` は、自作の `eql?` を順に呼ぶ（docs/decisions/2027-01-01-object-show-order-keys.md）
class W
  def initialize(v) = @v = v
  attr_reader :v
  def eql?(o) = (puts "eql #{v}"; o.is_a?(W) && v == o.v)
  def hash = v.hash
end
S = Struct.new(:a, :b)
D = Data.define(:x)
def t(a, b) = a.eql?(b)
p t([W.new(1), W.new(2)], [W.new(1), W.new(3)])
p t(S.new(W.new(1), 2), S.new(W.new(1), 2)), t(D.new(x: W.new(1)), D.new(x: W.new(1)))
p t({ a: W.new(1) }, { a: W.new(1) }), t({ a: 1 }, [1]), t([1], { a: 1 }), t([W.new(1)], [1]), t([1], [W.new(1)])
p t([1.0], [1]), t([[1, [W.new(1)]]], [[1, [W.new(1)]]]), t(nil, W.new(1)), t("a", W.new(1)), t(:a, W.new(2)), t(1, W.new(1))
p t(1..2, W.new(1)), t(1r, W.new(1))
a = [W.new(5)]
p t(a, a), t(a, [a[0]])
r1 = [1]; r1 << r1
r2 = [1]; r2 << r2
p t(r1, r2)
p t(a[0], a[0])
