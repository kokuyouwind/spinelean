# Enumerable を include するクラスの each の、引数と、値を2つ以上渡す yield
class Shelf
  include Enumerable
  def initialize(*xs) = @xs = xs
  def each(&b) = @xs.each(&b)
end

class Passed
  include Enumerable
  def initialize = @xs = [3, 1, 2]
  def each(...) = @xs.each(...)
end

class Rest
  include Enumerable
  def initialize = @xs = [5, 4]
  def each(*a, &b) = a.empty? ? @xs.each(&b) : @xs.each(*a, &b)
end

class Count
  include Enumerable
  def each(n = 2, by: 10, **more)
    n.times { |i| yield i * by + more.size }
    self
  end
end

class Pairs
  include Enumerable
  def initialize = @cells = [[1, 2], [3, 4]]
  def each
    return enum_for(:each) unless block_given?

    @cells.each { |a, b| yield a, b }
  end
end

class Mixed
  include Enumerable
  def each
    yield nil
    yield 1
    yield 2, 3
    yield [4, 5]
  end
end

double = ->(x) { x * 2 }
p double.call(4)
p Shelf.new(3, 4).map { |x| x + 1 }, Shelf.new.to_a, Shelf.new(9, 8).sort
p Passed.new.sort, Passed.new.include?(1)
p Rest.new.to_a, Rest.new.max
p Count.new.to_a, Count.new.sum

# そのまま渡すメソッドの、引数が1つのブロックは、1つ目の値だけを受ける
p Pairs.new.map { |x| x }, Pairs.new.map { |a, b| a + b }, Pairs.new.flat_map { |x| [x] }
Pairs.new.each { |x| p x }
p(Pairs.new.each { |a, b| break b })
# まとめるメソッドは、配列を受ける
p Pairs.new.to_a, Pairs.new.select { |x| x == [3, 4] }, Pairs.new.first, Pairs.new.include?([1, 2])
p Pairs.new.each_with_index { |x, i| p [x, i] }.class
p Pairs.new.inject { |a, b| [a, b] }, Pairs.new.to_h
p Pairs.new.each.first, Pairs.new.each.to_a, Pairs.new.each.map { |x| x }
for x in Pairs.new
  p x
end
for x, y in Pairs.new
  p [y, x]
end

p Mixed.new.to_a, Mixed.new.count, Mixed.new.map { |a, b| [a, b] }
p Mixed.new.find { |x| x }, Mixed.new.first(3)
Mixed.new.each_cons(2) { |x| p x }
