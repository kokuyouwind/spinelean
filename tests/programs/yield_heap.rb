# 段階5: ヒープに置くクラス（attr_accessor）のメソッドの yield と、組み込みのブロックの中から渡したブロックへの yield
class Counter
  attr_accessor :n

  def initialize
    @n = 0
  end

  def tick
    @n = @n + 1
    yield @n
  end

  def ticks(k)
    k.times { |i| tick { |v| yield v * 100 + i } }
    @n
  end
end

c = Counter.new
3.times { c.tick { |v| puts v } }
puts c.ticks(2) { |w| puts w }
puts c.n
