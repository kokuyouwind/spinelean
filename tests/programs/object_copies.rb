# ふつうのクラスと Struct・Data のオブジェクトの dup・clone と、initialize_copy など（docs/decisions/2026-12-24-object-copies.md）
class Board
  attr_reader :cells, :log

  def initialize(cells)
    puts "new"
    @cells = cells
    @log = []
  end

  def initialize_copy(other)
    super
    @cells = other.cells.dup
  end
end

class Scored < Board
  attr_accessor :score

  def initialize(cells, score)
    super(cells)
    @score = score
  end

  def initialize_dup(other)
    super
    @log += [:dup]
  end

  def initialize_clone(other, freeze: nil)
    super
    @log += [[:clone, freeze]]
  end

  def twin = dup
end

class Plain
  attr_accessor :item
  def set? = defined?(@item) ? true : false
end

def copy(x) = x.dup

a = Scored.new([1, 2], 10)
b = a.dup
b.cells << 3
b.score = 20
p a.cells, b.cells, a.score, b.score, b.log, b.class, a.equal?(b)
p a.clone.log, a.clone(freeze: true).log, a.twin.log

frozen = Board.new([0]).freeze
p frozen.dup.frozen?, frozen.clone.frozen?, frozen.clone(freeze: false).frozen?

plain = Plain.new
p plain.dup.set?
plain.item = [5]
other = plain.dup
other.item << 6
p other.set?, plain.item

Point = Struct.new(:x, :y)
Size = Data.define(:w)
s = Point.new([1], 2)
t = s.dup
t.y = 9
t.x << 7
p s, t, Size.new(3).dup
p [nil, 1, :a, 2.5, true, [1], "s"].map { |x| copy(x) }
p [Plain.new, nil].map(&:dup).map(&:class)
