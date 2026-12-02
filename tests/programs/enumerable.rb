# 段階44: include Enumerable（docs/decisions/2026-12-02-enumerable.md）。each を書いたクラスに Enumerable のメソッドを写す
class Trio
  include Enumerable
  attr_reader :a, :b, :c

  def initialize(a, b, c)
    @a = a
    @b = b
    @c = c
  end

  def each
    yield @a
    yield @b
    yield @c
    self
  end
end

class Shelf
  include Enumerable

  def initialize
    @items = []
  end

  def add(x)
    @items << x
    self
  end

  def each
    @items.each { |x| yield x }
  end
end

class Countdown
  include Enumerable

  def initialize(n)
    @n = n
  end

  def each
    i = @n
    while i > 0
      yield i
      i -= 1
    end
    self
  end

  # 本体で定義したメソッドは Enumerable のものより先に見つかる
  def first
    @n
  end
end

class Ver
  include Comparable
  attr_reader :major

  def initialize(major)
    @major = major
  end

  def <=>(other)
    @major <=> other.major
  end
end

class Line
  include Enumerable

  def initialize(vs)
    @vs = vs
  end

  def each
    @vs.each { |v| yield v }
  end
end

t = Trio.new(3, 1, 2)
p t.to_a
p t.entries
p t.map { |x| x * 2 }
p t.collect { |x| x + 1 }
p t.select { |x| x > 1 }
p t.filter { |x| x.odd? }
p t.find_all { |x| x.even? }
p t.reject { |x| x > 1 }
p t.filter_map { |x| x * 10 if x != 1 }
p t.partition { |x| x.odd? }
p t.take_while { |x| x > 2 }
p t.find { |x| x < 3 }
p t.detect { |x| x > 5 }
p t.find_index(2)
p t.find_index { |x| x == 1 }
p t.find_index(9)
p t.include?(1)
p t.member?(7)
p t.count
p t.count(2)
p t.count { |x| x >= 2 }
p t.sum
p t.sum(100)
p t.sum { |x| x * x }
p t.min
p t.max
p t.sort
p t.inject { |s, x| s * x }
p t.inject(10) { |s, x| s - x }
p t.reduce(0) { |s, x| s + x }
t.each_with_index { |x, i| puts "#{i}: #{x}" }
p t.each_with_object([]) { |x, acc| acc << x * 3 }
p t.first
p t.first(2)
p t.first(0)
p t.take(1)
p t.any? { |x| x > 2 }
p t.all? { |x| x > 2 }
p t.none? { |x| x > 2 }
p t.any?
p t.is_a?(Enumerable)
p t.map { |x| next 0 if x == 1; x }
p t.map { |x| break x * 100 if x == 1; x }
p t.find { |x| x == 1 } + t.b

s = Shelf.new.add("pear").add("fig").add("apple")
p s.map { |x| x.length }
p s.min
p s.max
p s.sum("")
p s.include?("fig")
s.each_with_index { |x, i| puts "#{i} #{x}" }
p s.first(5)
p Shelf.new.min
p Shelf.new.inject { |a, b| a + b }
p Shelf.new.first
p Shelf.new.sum

c = Countdown.new(4)
p c.to_a
p c.first
p c.sum
p c.select { |x| x.even? }
p c.inject { |a, x| a * x }
p c.max

l = Line.new([Ver.new(2), Ver.new(5), Ver.new(1)])
p l.max.major
p l.min.major
p l.map { |v| v.major }
p l.count { |v| v > Ver.new(1) }

pairs = Line.new([[1, 2], [3, 4]])
p pairs.map { |a, b| a * b }
p pairs.inject(0) { |s, pr| s + pr[0] }
p pairs.to_a

begin
  p Line.new([1, "x"]).max
rescue ArgumentError => e
  puts e.message
end
begin
  t.first(-2)
rescue ArgumentError => e
  puts e.message
end
begin
  Line.new([1, "x"]).sum
rescue TypeError => e
  puts e.message
end
