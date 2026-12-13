# クラスの本体の定数・クラスの関数 `def self.f`・引数のない `private`・`Array.new(n, v)`（docs/decisions/2026-12-13-class-consts-functions.md）
class Grid
  SIDE = 4
  CELLS = SIDE * SIDE
  NAME = 'grid'.freeze
  EMPTY = 0

  def self.index(x, y) = (y * SIDE) + x
  def self.corner = index(SIDE - 1, SIDE - 1)
  def self.both(x) = self.index(x, x) + Grid.corner

  def initialize
    @cells = Array.new(CELLS, EMPTY)
    @marks = Array.new(SIDE)
  end

  def put(x, y, v)
    @cells[Grid.index(x, y)] = v
    mark(y)
    self
  end

  def count = @cells.count { |c| c != EMPTY }
  def marks = @marks

  def labels
    (0...SIDE).map { |i| "#{NAME}#{i}" }
  end

  private

  def mark(y)
    @marks[y] = true
  end

  # インスタンスのメソッドには allocate の名前を使える（Class#allocate とは別）
  def allocate(n)
    n * SIDE
  end
end

class Tiles < Grid
  def area = Grid::CELLS
end

puts Grid::SIDE
puts Grid::CELLS
puts Grid::NAME
puts Grid.index(1, 2)
puts Grid.corner
puts Grid.both(1)
g = Grid.new
g.put(0, 0, 5).put(3, 1, 7)
puts g.count
p g.marks
p g.labels
puts Tiles.new.area
w = 'w'
row = Array.new(3, w)
p row
p Array.new(2)
p Array.new(0, 1)
