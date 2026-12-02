# 段階47: zip・minmax・minmax_by と、ブロックの引数の入れ子の分解 |(k, v), memo|
p [1, 2, 3].zip([4, 5], [6])
p [1, 2].zip
p [1, 2].zip([3], [4, 5], [6])
p((1..3).zip([4, 5, 6]))
p({ a: 1 }.zip([2]))
[1, 2].zip([3, 4]) { |a, b| p [a, b] }
p([1, 2].zip([3, 4]) { })
names = %w[ann bob]
ages = [31, 27]
names.zip(ages).each { |(n, a)| puts "#{n}: #{a}" }
p [3, 1, 2].minmax, (1..4).minmax, [].minmax, (3..1).minmax
p({ x: 3, y: 1, z: 3 }.minmax_by { |k, v| v })
p %w[aa b ccc dd e].minmax_by { |s| s.length }
p [5, 3, 9, 1, 7].minmax_by { |x| -x }
p((1..6).minmax_by { |x| x % 3 })
p [].minmax_by { |x| x }
p [2, 2, 2].minmax_by { |x| 0 }

h = { "a" => 1, "b" => 2 }
p(h.each_with_object([]) { |(k, v), memo| memo << k * v })
p(h.inject(0) { |s, (k, v)| s + k.length * v })
k = 10
[[1, 2], [3, 4]].each { |(k, v)| p k + v }
p k
def two
  yield 1, 2
end
two { |(x, y)| p [x, y] }
[[5, 6]].each_with_index { |(a, b), i| p [a, b, i] }

class Bag
  include Enumerable

  def initialize(xs)
    @xs = xs
  end

  def each
    @xs.each { |x| yield x }
    self
  end
end
p Bag.new([5, 3, 9, 1, 7]).minmax
p Bag.new([5, 3, 9, 1]).minmax
p Bag.new([]).minmax
p Bag.new([1, 2]).zip([3, 4], [5])
p(Bag.new(%w[kiwi fig banana]).minmax_by { |s| s.length })
