# 名前のない Struct で2つの値を返すメソッド（docs/decisions/2026-12-25-anonymous-records.md）。
EDGES = %i[low high].freeze

def ordered(a, b)
  span = Struct.new(*EDGES)
  a < b ? span.new(a, b) : span.new(b, a)
end

def width(a, b)
  s = ordered(a, b)
  s.high - s.low
end

p width(3, 10)
p width(10, 3)
p width(-4, 4)
p ordered(5, 2)
puts "#{ordered(1, 2)}"
size = Struct.new(:w, :h) do
  def area = w * h
end
p size.new(3, 4).area, size.name, size.new(3, 4)
