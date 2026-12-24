# Enumerator.new { |y| … } のいろいろな形（docs/decisions/2026-12-24-enumerator-new.md）
squares = Enumerator.new do |y|
  4.times { |i| y << i * i }
  y << 16 << 25
  y.yield(36)
end
p squares.to_a
p squares.first, squares.first(3), squares.take_while { |v| v < 10 }
p squares.map { |v| v + 1 }, squares.select { |v| v.even? }, squares.include?(25)
squares.each_with_index { |v, i| puts "#{i}: #{v}" if i > 4 }
p squares.each_slice(3).to_a, squares.with_index(1).to_a.last

# 終わりのない列
def fibonacci
  Enumerator.new do |y|
    a = 0
    b = 1
    loop do
      y << a
      a, b = b, a + b
    end
  end
end
p fibonacci.take(10)
p fibonacci.lazy.select { |v| v.even? }.first(4)
p(fibonacci.each { |v| break v if v > 50 })

# 外の変数を読み書きする
runs = 0
log = []
counted = Enumerator.new do |y|
  runs += 1
  log << "run #{runs}"
  y << runs
  log << "after"
end
p counted.to_a, counted.map { |v| v * 10 }
p runs, log

# クラスのメソッドの中で、self と @x を使う
class Tree
  def initialize(value, left, right)
    @value = value
    @left = left
    @right = right
  end

  def walk
    @left.walk { |v| yield v } if @left
    yield @value
    @right.walk { |v| yield v } if @right
  end

  def values
    Enumerator.new do |y|
      walk { |v| y << v }
      y << total
    end
  end

  def total = @value + (@left ? @left.total : 0) + (@right ? @right.total : 0)
end
tree = Tree.new(4, Tree.new(2, nil, Tree.new(3, nil, nil)), Tree.new(6, nil, nil))
p tree.values.to_a, tree.values.each_slice(2).map { |vs| vs.sum }

# 値を2つずつ渡す
pairs = Enumerator.new do |y|
  y.yield(:a, 1)
  y.yield(:b, 2)
end
p pairs.to_a, pairs.to_h { |k, v| [v, k] }
pairs.each { |k, v| puts "#{k}=#{v}" }
