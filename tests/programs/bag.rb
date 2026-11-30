# 段階5（yield）の目標プログラム: 整数を入れる袋のクラス。each と inject（畳み込み）を yield で自作し、
# sum と count_if をその上に作る。定理は lean/SpinelSem/YieldExamples.lean。
class Bag
  def initialize
    @items = []
  end

  def add(x)
    @items.push(x)
    self
  end

  def each
    i = 0
    while i < @items.size
      yield @items[i]
      i = i + 1
    end
    self
  end

  def inject(acc)
    each { |x| acc = yield(acc, x) }
    acc
  end

  def sum
    inject(0) { |s, x| s + x }
  end

  def count_if
    n = 0
    each { |x| n = n + 1 if yield(x) }
    n
  end
end

b = Bag.new
b.add(3).add(1).add(4).add(1).add(5)
t = 0
b.each { |x| t = t + x * x }
puts t
puts b.sum
puts b.inject(1) { |p, x| p * x }
puts b.count_if { |x| x > 2 }
puts b.inject(0) { |m, x| if x > m then x else m end }
