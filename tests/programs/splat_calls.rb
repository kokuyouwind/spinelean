# 呼び出しの引数の `*xs`（docs/decisions/2026-12-23-splat-arguments.md）
def note(v)
  puts "note #{v.inspect}"
  v
end

def three(a, b = :b, c = :c) = [a, b, c]
def rest(a, *r) = [a, r]

xs = [1, 2]
none = []
p three(*xs), three(*xs, 3), three(0, *xs), three(*[7]), three(*nil, 8), three(9, *none)
p rest(*xs), rest(*xs, *xs), rest(note(0), *note([4, 5]), note(6))
p three(*(1..3)), three(*{ k: 1 }), three(*5)

begin
  three(*xs, *xs)
rescue ArgumentError => e
  puts e.message
end
begin
  rest(*none)
rescue ArgumentError => e
  puts e.message
end

# 後ろの引数が配列を変えても、並べるのは先に読んだ中身
ys = [1, 2, 3]
p rest(*ys, ys.pop), ys

# 組み込みのメソッド
a = [0]
p a.push(*xs, 3), a.concat([4], *[[5], [6]])
p [[1, [2, 3]]].dig(*[0, 1, 0]), [5, 6, 7].values_at(*xs), [3, 4].first(*[1]), [3, 4].first(*none)
puts format("%d-%d", *xs)
puts(*xs, "end")
p(*xs)
p(*none)
x = p(*[8])
p x
p "abc".center(*[7, "*"])
p nil&.push(*xs)

# yield・return・next・多重代入
def give(*r) = yield(*r)
p give(1, 2) { |m, n| [n, m] }
def many(v) = (return 0, *v)
p many(xs), [1, 2].map { |v| next *xs, v }
m, n = *xs
p m, n

class Point
  NAMES = %i[x y].freeze
  attr_reader(*NAMES)
  def initialize(x, y = 0)
    @x = x
    @y = y
  end

  def moved(dx, dy) = Point.new(*[x + dx, y + dy])
  def to_a2 = [x, y]
end
p Point.new(*xs).to_a2, Point.new(*[3]).moved(*xs).to_a2

LOW = [1, 2, 3].freeze
def size_of(v)
  case v
  when *LOW, 0 then :low
  when String, *[:a, nil] then :other
  else :high
  end
end
p size_of(2), size_of(0), size_of("s"), size_of(nil), size_of(9)

def sign(v)
  case
  when v > 0 then 1
  when v < 0 then -1
  end
end
p sign(5), sign(-5), sign(0)
