# ブロックの受け渡しの残り（docs/decisions/2026-12-27-block-forms.md）
def try
  p yield
rescue ArgumentError, TypeError => e
  puts "#{e.class}: #{e.message}"
end

# 値にしたクラスの new と、initialize のブロック
class Shelf
  attr_reader :v

  def initialize(n = 1, &b)
    @v = [n, b ? b.call(n) : :none, size { |x| x + n }]
  end

  def size = block_given? ? yield(10) : 0
end

class Rack < Shelf
  def initialize(*r) = super
end

def build(k, *r, &b) = k.new(*r, &b).v
p build(Shelf), build(Shelf, 2) { |n| n * 5 }, build(Rack, 3) { |n| [n] }

# モジュールのメソッドと、クラスの関数の &b。中で呼ぶメソッドには渡らない
module Walk
  def self.each_two(a, b, &f)
    f ? [f.call(a), f.call(b), bare] : :no_block
  end

  def self.bare = block_given?
  def later(&f) = proc { |x| f.call(x) }
end

class Path
  include Walk
end
p Walk.each_two(1, 2) { |x| -x }, Walk.each_two(1, 2)
p Path.new.later { |x| x + 1 }.call(4)

# proc の中の yield と、代入し直す &b
def twice(&b)
  b = proc { |v| [yield(v), :twice] }
  [b.call(21), block_given?]
end
p twice { |v| v + 1 }

# proc の既定値は、引数の変数を見る
def share(n = 0, inc = -> { n += 1 })
  inc.call
  n
end
p share, share(3), share(3, -> { 9 })

# 組み込みのクラスに渡すブロック
sq = proc { |i| i * i }
none = nil
p Array.new(3, &sq), Array.new(2, 7, &none), Hash.new(5, &none)[:q], Hash.new(&proc { |h, k| [k, h.size] })[:q]
try { Hash.new(5, &sq) }
try { Array.new(1, 2, 3, &none) }
p proc(&sq).equal?(sq)
i = 0
loop(&proc { i += 1; raise StopIteration if i > 2 })
p i

# 正しくないバイトの並び
p "a\xFFb\xE3\x81c".scrub { |b| "<#{b.bytes.join(",")}>" }
p "é\xC3".scrub { "?" }, "ok".scrub { raise "not called" }
try { "\xFF".scrub { |b| b } }
try { "\xFF".scrub { 1 } }
try { "\xFF".scrub("!") { "?" } }
