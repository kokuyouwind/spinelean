# クラスが定義する演算子と to_s（docs/decisions/2026-12-23-library-rewrite.md）
class Money
  attr_reader :yen
  def initialize(yen)
    @yen = yen
  end
  def +(other) = Money.new(@yen + other.yen)
  def -@ = Money.new(-@yen)
  def *(n) = Money.new(@yen * n)
  def ==(other) = other.is_a?(Money) && @yen == other.yen
  def <(other) = @yen < other.yen
  def to_s = "#{@yen}円"
end

class Row
  def initialize(cells)
    @cells = cells
  end
  def [](i) = @cells[i]
  def []=(i, v)
    @cells[i] = v
  end
  def <<(v)
    @cells << v
    self
  end
end

a = Money.new(120)
b = Money.new(80)
puts a + b
puts "合計 #{a + b * 2}"
puts (-a).yen
puts a + b == Money.new(200), a == 120
puts b < a
puts [a, b].join("、")
puts [a, nil, [b]]
puts [a, b].map(&:to_s).inspect
c = a
c += b
puts c, a

row = Row.new([a, 1])
row << b << 3
row[1] = 10
row[3] += 4
puts row[0], row[1], row[2], row[3]
puts 1 + 2, "x" + "y", [1] + [2], -5
