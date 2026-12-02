# 段階45: 残りの Enumerable と、Array・Range の each_with_object、Range・Integer の step（docs/decisions/2026-12-02-enum-more.md）
class Shelf
  include Enumerable

  def initialize
    @items = []
  end

  def add(x)
    @items << x
    self
  end

  def each
    @items.each { |x| yield x }
    self
  end
end

class Countdown
  include Enumerable

  def initialize(n)
    @n = n
  end

  def each
    i = @n
    while i > 0
      yield i
      i -= 1
    end
    self
  end
end

class Word
  include Comparable
  attr_reader :w

  def initialize(w)
    @w = w
  end

  def <=>(other)
    @w.length <=> other.w.length
  end
end

shelf = Shelf.new
shelf.add(5).add(3).add(8).add(1).add(9).add(2)
words = Shelf.new
words.add("pear").add("fig").add("apple").add("kiwi")

# min_by・max_by（キーが同じなら最初のもの）
p shelf.min_by { |x| (x - 4).abs }
p shelf.max_by { |x| x % 4 }
p words.min_by { |w| w.length }
p words.max_by { |w| w.length }
p Shelf.new.min_by { |x| x }
p shelf.min_by(nil) { |x| -x }
p words.max_by { |w| Word.new(w) }.length
begin
  shelf.min_by { |x| x.even? ? x : "s" }
rescue ArgumentError => e
  puts "ArgumentError: #{e.message}"
end

# sort_by（キーがどれも違うとき）
p shelf.sort_by { |x| -x }
p words.sort_by { |w| w }
p words.sort_by { |w| w.length * 10 + w.ord % 7 }
p Shelf.new.add(1).sort_by { |x| nil }
p Countdown.new(4).sort_by { |x| x * x * x - 6 * x }

# group_by・tally・uniq
p shelf.group_by { |x| x % 3 }
p words.group_by { |w| w.length }
p Shelf.new.add(1).add(2).add(1).add(3).add(2).add(1).tally
p words.tally
p Shelf.new.add(3).add(1).add(3).add(2).add(1).uniq
p shelf.uniq { |x| x % 3 }
p words.uniq { |w| w.length }
p Countdown.new(0).uniq

# to_h
p Countdown.new(3).to_h { |i| [i, i * i] }
p Shelf.new.add([1, "a"]).add([2, "b"]).add([1, "c"]).to_h
begin
  Countdown.new(2).to_h { |i| [i] }
rescue ArgumentError => e
  puts "ArgumentError"
end

# each_slice・each_cons（self を返す）
shelf.each_slice(4) { |s| p s }
Countdown.new(6).each_slice(3) { |a, b, c| puts a + b + c }
Countdown.new(5).each_cons(3) { |w| p w }
Countdown.new(2).each_cons(3) { |w| p w }
p Countdown.new(3).each_cons(1) { |w| w }.min
begin
  shelf.each_slice(0) { |s| p s }
rescue ArgumentError => e
  puts "ArgumentError: #{e.message}"
end
begin
  shelf.each_cons(-1) { |s| p s }
rescue ArgumentError => e
  puts "ArgumentError: #{e.message}"
end
kept = []
Countdown.new(4).each_cons(2) { |w| kept << w; w << 0 }
p kept

# flat_map・collect_concat・reverse_each
p Countdown.new(3).flat_map { |i| [i, -i] }
p shelf.collect_concat { |x| x > 4 ? [x, [x]] : x }
words.reverse_each { |w| puts w }
p Countdown.new(3).reverse_each { |i| puts i }.max

# break で途中で止める
p Countdown.new(3).sort_by { |x| break x * 100 if x == 2; x }
p Countdown.new(3).group_by { |x| break :stop if x == 1; x }

# Array・Range の each_with_object
p [3, 1, 2].each_with_object([]) { |x, acc| acc << x * 10 }
counts = %w[a b a c a].each_with_object({}) { |w, h| h[w] = h.fetch(w, 0) + 1 }
p counts
p (1..4).each_with_object([0]) { |i, acc| acc[0] += i }
p (1...1).each_with_object(:memo) { |i, m| p i }
p [1, 2, 3, 4].each_with_object([]) { |x, acc| break acc if x > 2; acc << x }

# Range・Integer の step
r = []
(1..10).step(3) { |i| r << i }
p r
r = []
(1...10).step(3) { |i| r << i }
p r
r = []
(10..1).step(-4) { |i| r << i }
p r
r = []
(10...2).step(-4) { |i| r << i }
p r
r = []
(5..1).step(2) { |i| r << i }
p r
r = []
1.step(10, 4) { |i| r << i }
p r
r = []
10.step(1, -3) { |i| r << i }
p r
r = []
3.step(1) { |i| r << i }
p r
p 1.step(3) { |i| }
p (2..8).step(2) { |i| break i * 10 if i > 5 }
begin
  (1..3).step(0) { |i| p i }
rescue ArgumentError => e
  puts "ArgumentError: #{e.message}"
end
begin
  1.step(3, 0) { |i| p i }
rescue ArgumentError => e
  puts "ArgumentError: #{e.message}"
end
