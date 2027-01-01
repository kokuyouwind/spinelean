# 配列の `*` と `join`、`to_ary` を持つ要素の `to_h`（docs/decisions/2027-01-01-object-show-order-keys.md）
class Pair
  def initialize(k, v)
    @k = k
    @v = v
  end
  def to_ary = [@k, @v]
end
def t
  yield
rescue StandardError => e
  puts "#{e.class}: #{e.message}"
end
t { p [Pair.new(1, 2), [3, 4]].to_h }
t { p [Pair.new(1, 2), 3].to_h }
t { p [Pair.new(1, 2), [3]].to_h }
t { p [Pair.new(1, 2), 3] * "+", [Pair.new(1, [2, 4])].join("-") }
t { p [1].eql?(Pair.new(1, 2)), "a".eql?(Pair.new(1, 2)) }
t { p [1, 2].join(1) }
t { p [1, 2].join([1]) }
t { p [1, 2].join(1..2) }
t { p [1, 2].join(:a) }
