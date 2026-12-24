# 中身のわからない Proc を `&` で組み込みのメソッドに渡す形と、可変長引数のメソッドにブロックを渡す形
fs = { double: proc { |x| x * 2 }, inc: ->(x) { x + 1 }, pair: proc { |a, b| [a, b] } }
fs.each_value { |f| p [1, 2, 3].map(&f) }
p [[1, 2], [3]].map(&fs[:pair]), { a: 1, b: 2 }.map(&fs[:pair])
tests = [proc { |k, v| v > 1 }, proc { |a, b| b <=> a }, proc { |a, x| a + x }]
p({ a: 1, b: 2 }.select(&tests[0]), [2, 3, 1].sort(&tests[1]), (1..4).inject(&tests[2]))

class Bag
  def initialize(xs)
    @xs = xs
  end

  def each(&b)
    @xs.each(&b)
    self
  end

  def tally(*names, &b)
    names.map { |n| "#{n}=#{@xs.count(&b)}" }
  end

  def around(first, *rest)
    rest.map { |r| yield(first, r) }
  end
end

bag = Bag.new([4, 5, 6])
out = []
sinks = [proc { |x| out << x }]
bag.each(&sinks[0])
p out
p bag.tally(:even, :all) { |x| x.even? }, bag.tally { |x| x > 0 }
p bag.around(1, 2, 3) { |a, b| a * 10 + b }, bag.around(1) { |a, b| a }
