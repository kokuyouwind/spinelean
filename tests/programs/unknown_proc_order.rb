# 中身のわからない Proc と Method の値: 評価の順、渡す値の数、ブロック（docs/decisions/2026-12-24-instance-exec-fixes.md）
class Item
  def initialize(v)
    @v = v
  end

  def each_of(*xs) = xs.map { |x| yield(x) + @v }
end

# 引数の中で k に代入した後に、&k を読む
item = Item.new(10)
k = ->(x) { 1 }
p item.instance_exec((k = ->(x) { x + 2 }; 9), &k)

m = item.method(:each_of)
p m.[](1, 2) { |a| a * 2 }

# 値を1つ渡す Enumerator
f = [proc { |a| a }, nil][0]
xs = [1, 2, 3]
p 3.times.map(&f), xs.each.map(&f)
