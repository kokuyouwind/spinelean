# 中身のわからない値を & で組み込みのメソッドに渡す形と、組み込みと同じ名前の自作のメソッドにブロックを書く形
# （docs/decisions/2026-12-24-block-values.md）

class Shelf
  def initialize(items) = @items = items

  def each(&blk)
    @items.each(&blk)
    self
  end

  def visit(x) = yield(x)
  def held(&blk) = blk.nil? ? :none : blk.call(@items[0])
end

class Pairs
  def visit(x)
    yield x, x + 1
  end
end

def convert(xs, how) = xs.map(&how)
def visit_all(xs, how) = xs.map { |x| x.visit(3, &how) }
def fetch_or(h, k, d, &b) = h.fetch(k, d, &b)
def join(h, o, &b) = h.merge(o, &b)

# Symbol・Hash・Proc・lambda
p convert([1, 2, 3], :succ)
p convert([1, 2, 3], { 1 => 10, 3 => 30 })
p convert([1, 2, 3], proc { |x| x * 2 })
p convert(["a", "bc"], :size)
begin
  convert([1], :upcase)
rescue NoMethodError => e
  p e.class
end

# yield で呼ぶ自作のメソッド
p visit_all([Shelf.new([]), Pairs.new], proc { |x, y| [x, y] })
begin
  p visit_all([Shelf.new([])], lambda { |x| x + 1 })
  p visit_all([Pairs.new], lambda { |x| x + 1 })
rescue ArgumentError => e
  p e.class
end

# 自作の each(&blk) と、組み込みの each に、同じ所でブロックを書く
total = 0
[Shelf.new([1, 2]), [3, 4], (5..6)].each { |xs| xs.each { |x| total += x } }
p total
s = Shelf.new([7, 8])
p s.held, s.held { |x| x + 1 }, s.held(&:to_s)

# Hash の merge と、既定値つきの fetch
p join({ a: 1, b: 2 }, { a: 5, c: 6 }), join({ a: 1, b: 2 }, { a: 5, c: 6 }) { |k, a, b| [k, a + b] }
p fetch_or({ a: 1 }, :a, 0), fetch_or({ a: 1 }, :z, 0), fetch_or({ a: 1 }, :a, nil) { |k| k }
