# 後に書いた Enumerable のクラスと、式の値の to_enum（docs/decisions/2026-12-31-class-value-send.md）
def two(x) = x.to_enum(:each_slice, 2)
p two([1, 2, 3]).to_a
class Pairs
  include Enumerable
  def each
    yield 1
    yield 4
    yield 5
  end
end
class Sub < Pairs; end
p two(Pairs.new).to_a, two(Sub.new).to_a, two([3]).next
