# ブロック・proc・lambda のキーワード引数・`**opts`・`**nil`（harness/source_rewrite_procs.rb が読む前に書き換える。
# docs/decisions/2026-12-24-proc-keywords.md）

# 組み込みのメソッドはキーワードを渡さないので、いつも既定値になる。キーワード引数だけでは、1つの配列を分けて受け取らない
[1, 2].each { |x, step: 10| p x + step }
[[1, 2]].each { |a, k: 0| p [a, k] }
[[1, 2]].each { |a, b, k: (a + b), **rest| p [a, b, k, rest] }

# yield で渡すキーワード
def each_line_item
  yield "pen", price: 100
  yield "ink", price: 250, count: 3
end
each_line_item { |name, price:, count: 1| puts "#{name} #{price * count}" }
each_line_item { |name, **opts| p [name, opts] }
each_line_item { |name, opts| p [name, opts] }

# proc は値が足りなくてもよいが、必須のキーワードがなければ ArgumentError
def tried
  p yield
rescue ArgumentError => e
  puts e.message
end
area = ->(w, h: w, scale: 1) { w * h * scale }
tried { area.call(3) }
tried { area.call(3, h: 4) }
tried { area.call(3, scale: 2, h: 5) }
tried { area.call(3, depth: 1) }
tried { area.call(h: 4) }
pair = proc { |a, b, key:| [a, b, key] }
tried { pair.call(1, key: 2) }
tried { pair.call([1, 2], key: 3) }
tried { pair.call([1, 2]) }

# `**h` で渡す。空なら何も渡さないのと同じ
show = proc { |*args, **opts| [args, opts] }
none = {}
some = { x: 1 }
p show.call(1, **none), show.call(1, **some), show.call(1, **some, y: 2), show.call(some)
one = ->(v) { v }
tried { one.call(**some) }
tried { one.call(**none) }

strict = proc { |a, **nil| a }
tried { strict.call(1) }
tried { strict.call(1, k: 2) }

# 既定値は、ほかの引数が決まってから左から決まる。外側の同じ名前の変数は変わらない
size = 7
box = ->(w, h = w + 1, size: w * h, label: "#{size}") { [w, h, size, label] }
p box.call(2), box.call(2, 5), box.call(2, size: 9), size
p box.arity, area.arity, pair.arity, box.parameters

# クラスの関数の `&b` と、後ろに必須の引数を持つ def、分解する引数を持つ def
class Report
  def self.build(title, width = 3, &fmt) = new(title, width, &fmt)

  def initialize(title, width, &fmt)
    @title = title
    @width = width
    @fmt = fmt
  end

  def show = @fmt ? @fmt.call(@title * @width) : @title
end
puts Report.build("ab") { |s| "<#{s}>" }.show
puts Report.build("cd", 2) { |s| s.upcase }.show
puts Report.build("ef").show

class Row
  def cells(first, *middle, last) = [first, middle, last]
end

class Pair
  def cells(first, middle = 0, last) = [last, middle, first]
end
[Row.new, Pair.new].each { |r| p r.cells(1, 2), r.cells(1, 2, 3) }
begin
  Pair.new.cells(1)
rescue ArgumentError => e
  puts e.message
end

def distance((x1, y1), (x2, y2)) = (x1 - x2).abs + (y1 - y2).abs
p distance([1, 2], [4, 6])
