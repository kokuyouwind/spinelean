# Enumerable を include したクラスの、ブロックなしの each_slice など（docs/decisions/2026-12-24-inject-names.md）
class Bag
  include Enumerable

  def initialize(*items) = @items = items

  def each
    @items.each { |x| yield x }
    self
  end
end

bag = Bag.new(4, 5, 6)
p bag.each_slice(2).to_a, bag.each_cons(2).map { |a, b| a + b }, bag.each_with_index.to_a, bag.reverse_each.to_a, bag.each_entry.to_a
p bag.each_with_index.map { |x, i| x * i }, bag.map.with_index(1) { |x, i| [i, x] }, bag.select.with_index { |_, i| i != 1 }
p bag.min_by.each { |x| (x - 5).abs }, bag.max_by.with_index { |_, i| -i }
p [1, 2, 3].each_slice(2).to_a, (1..3).each_with_index.to_a
