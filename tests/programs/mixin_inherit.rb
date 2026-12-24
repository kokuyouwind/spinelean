# Enumerable・Comparable を include したクラスの継承（docs/decisions/2026-12-24-mixin-inheritance.md）
class Coll
  include Enumerable
  def initialize(*xs) = @xs = xs
  def each
    @xs.each { |x| yield x }
    self
  end
end

# each を受けつぐもの。レシーバなしで Enumerable のメソッドを呼ぶ
class Kid < Coll
  def twice = map { |x| [x, x] }
  def best = max
  def total = inject { |a, b| a + b }
end

# each を定義し直すものと、もう1段の継承
class Scaled < Coll
  def each
    @xs.each { |x| yield x * 10 }
    self
  end
end

class Capped < Scaled
  def first = :own_first
  def sum = super + 1
end

k = Kid.new(3, 1, 2)
p k.twice, k.best, k.total, k.sort, k.first, k.include?(2)
k.each_slice(2) { |xs| p xs }
p k.map(&:to_s), k.select(&:odd?), k.inject(&:+), k.group_by(&:even?)
s = Scaled.new(1, 2)
p s.to_a, s.sum, s.min
s.each_with_object([]) { |x, a| p x }
c = Capped.new(4, 5)
p c.first, c.sum, c.reduce(:+)
p c.is_a?(Enumerable), Capped < Enumerable, c.count

# each は上のクラス、include Enumerable は下のクラス
class Bare
  def each
    yield 2
    yield 1
  end
end

class Listed < Bare
  include Enumerable
end
p Listed.new.sort, Listed.new.map { |x| x * x }

# Comparable
class Ver
  include Comparable
  attr_reader :n
  def initialize(n) = @n = n
  def <=>(o) = o.is_a?(Ver) ? n <=> o.n : nil
end

class Release < Ver; end

class Tagged < Ver
  def initialize(n, tag)
    @n = n
    @tag = tag
  end
end

def t = (p(yield) rescue puts($!.message))
a = Ver.new(1)
b = Release.new(1)
d = Tagged.new(2, "x")
t { a == b }
t { b != d }
t { [b, d, a].max.n }
t { [d, b].sort.map { |v| v.n } }
t { [d, b].min.n }
t { b < d }
t { d.clamp(a, b).n }
t { b.clamp(d, a) }
t { b.between?(a, d) }
t { a < 3 }
t { b < 3 }
t { d >= "x" }
t { b.is_a?(Comparable) }
t { [a].include?(b) }
t { [d, a].index(b) }
t { { b => 1 }[Release.new(1)] }

# <=> は上のクラス、include Comparable は下のクラス
class Size
  attr_reader :n
  def initialize(n) = @n = n
  def <=>(o) = n <=> o.n
end

class Ranked < Size
  include Comparable
end
t { Ranked.new(1) < Ranked.new(2) }
t { Ranked.new(1) == Ranked.new(1) }
t { [Ranked.new(3), Ranked.new(2)].min.n }
