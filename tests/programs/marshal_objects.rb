# ふつうのクラス・Struct・Data のオブジェクトの Marshal（docs/decisions/2026-12-25-marshal-objects.md）

class Item
  attr_accessor :name, :price
  def initialize(name, price)
    @price = price
    @name = name
  end
end

class Box
  attr_reader :items, :best
  def initialize(items)
    @items = items
    @best = items.first
  end

  def note(text) = (@note = text)
  def noted = @note
end

Point = Struct.new(:x, :y)
Size = Data.define(:w, :h)

pen = Item.new("pen", 120)
box = Box.new([pen, Item.new("ink", 2**70)])

# 変数は、入れた順に書かれる
p Marshal.dump(pen)
p Marshal.dump(Point.new(1, 2.5))
p Marshal.dump(Size.new(w: 3, h: nil))

# 深い複製。同じオブジェクトを指すところは、複製の中でも同じオブジェクトになる
copy = Marshal.load(Marshal.dump(box))
copy.best.name = "brush"
copy.note("copied")
p copy.items.map(&:name), copy.items[0].equal?(copy.best), copy.items[1].price
p box.items.map(&:name), box.noted, copy.noted

# 自分を指すオブジェクト
loop_item = Item.new(nil, 0)
loop_item.name = loop_item
again = Marshal.load(Marshal.dump(loop_item))
p again.name.equal?(again), again.equal?(loop_item)

# 入れ子と、Hash の既定値
h = Hash.new(0)
h[:at] = Point.new(Size.new(w: 1, h: 2), [pen, pen])
back = Marshal.load(Marshal.dump(h))
p back[:at].x, back[:none], back[:at].y[0].equal?(back[:at].y[1])

# 書けないものと、読めないもの
def try
  yield
rescue TypeError, ArgumentError => e
  puts e.class
end
try { Marshal.dump(Item.new(proc { 1 }, 0)) }
try { Marshal.load("\x04\bo:\tNopei\x00".b) }
