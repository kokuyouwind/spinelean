# ブロックなしの find・sort_by などが返す Enumerator（docs/decisions/2026-12-24-inject-names.md）
class Bag
  include Enumerable

  def initialize(*items) = @items = items

  def each
    @items.each { |x| yield x }
    self
  end
end

xs = [3, 1, 2]
finder = xs.find
p finder.class, finder.each { |x| x < 3 }, finder.with_index { |_, i| i == 2 }
p xs.index.each { |x| x == 2 }, xs.rindex.each { |x| x < 3 }, xs.take_while.each { |x| x > 2 }, xs.drop_while.each { |x| x > 2 }
p xs.find(-> { :none }).each { |x| x > 5 }
p xs.sort_by.each { |x| -x }, xs.sort_by.with_index(1) { |_, i| -i }, xs.sort_by.each_with_index { |x, i| x * i }
p({ a: 1, b: 2 }.find.each { |_, v| v == 2 })
p xs.partition.each { |x| x.odd? }, xs.group_by.with_index { |_, i| i.even? }, [1, 2, 4].minmax_by.each { |x| (x - 2).abs * 10 + x }
p xs.collect_concat.each { |x| [x, x] }
bag = Bag.new(4, 5, 6)
p bag.sort_by.each { |x| -x }, bag.find.with_index { |_, i| i == 1 }
