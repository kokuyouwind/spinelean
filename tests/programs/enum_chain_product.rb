# Enumerator::Chain・Enumerator::Product と、ArithmeticSequence の添字（docs/decisions/2026-12-29-blockless-enumerable.md）
# spinel-refuses: 固定した版の Spinel は Enumerator の `+` を受けつけない
red = ["ann", "bob", "cid"].each
blue = ["dan", "eve"]
line = red + blue
p line.class, line.size, line.to_a
p line.each_with_index.to_a.last
p line.map(&:upcase), line.first(4)
p line.with_index(1).select { |name, i| i.odd? }
r = line.each { |name| name }
p r.equal?(line)

lanes = Enumerator::Product.new([1, 2], ["in", "out"])
p lanes.size, lanes.to_a
p Enumerator.product(1..2, [3]).to_a
p Enumerator::Chain.new([1], 2..3).inspect
p [1, 2].each.chain([3]), (1..3).each_slice(2)

steps = 1.step(9, 4)
p [10, 20, 30, 40, 50, 60, 70, 80, 90, 100][steps]
p steps == 1.step(9, 4), steps == 1.step(9, 5)

# Hash と自作の each から、1つずつ取り出す
class Walk
  def initialize(xs)
    @xs = xs
  end

  def each
    return to_enum(:each) unless block_given?

    @xs.each { |x| yield x, x * x }
    :done
  end
end

ages = { ann: 31, bob: 28 }.each
p ages.next, ages.peek, ages.next
walk = Walk.new([2, 3]).each
p walk.next, walk.next
begin
  walk.next
rescue StopIteration => e
  p e.result
end
