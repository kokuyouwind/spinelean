# 段階92: ブロックが受け手そのものを書き換える Hash・include Enumerable の uniq
# spinel-bug: reports/2026-12-05-enum-uniq-reads-first.md
# CRuby の Enumerable#uniq は each でブロックを呼ぶ。Hash の each（st_foreach）は毎回いまの組の値を読み直すので、
# ブロックがまだ読んでいない組の値を書き換えると、その値を読む。each の間に新しいキーを足すと RuntimeError になる。
# Range は書き換えられない（frozen）。each の間の Hash#delete は意味論の対象外なので使わない。

# 読んだ組の次のキーの値を 0 に書き換える: 書き換えた値を後の回で読む
def hash_uniq_zero_next(h)
  r = h.uniq { |k, v| h[k + 1] = 0 if h.key?(k + 1); v }
  [r, h]
end

# 読んだ組の値を 2 倍にする（いま読んでいる組の書き換えは渡した配列には効かない）
def hash_uniq_double(h)
  r = h.uniq { |k, v| h[k] = v * 2; v % 3 }
  [r, h]
end

# each の間に新しいキーを足す: RuntimeError。each の数は戻るので、そのあとは足せる
def hash_uniq_add_key(h)
  begin
    h.uniq { |k, v| h[k + 100] = v; v }
  rescue RuntimeError => e
    h[0] = -1
    [e.message, h]
  end
end

# 1回目のブロックで新しいキーを足す: uniq は RuntimeError で止まり、Hash は元のまま
def hash_uniq_raise(h)
  h.uniq { |k, v| h[k + 100] = v; v }
end

# 2回目のブロックで新しいキーを足して止まる。それまでの呼び出し元の変数の書き換えは残る
def hash_uniq_add_first(h)
  calls = 0
  begin
    h.uniq { |k, v| calls += 1; h["new"] = 1 if calls == 2; v }
  rescue RuntimeError
    calls
  end
end

class Bag
  include Enumerable

  def initialize(xs)
    @xs = xs
  end

  def each
    @xs.each { |x| yield x }
  end

  def push(x)
    @xs << x
  end

  def pop
    @xs.pop
  end

  def items
    @xs
  end
end

# include Enumerable のクラス: ブロックが受け手の中の配列から末尾を取り除く
def bag_uniq_pop(b)
  r = b.uniq { |x| b.pop; x }
  [r, b.items]
end

# ブロックが受け手に足す: 足した要素も each が渡す
def bag_uniq_grow(b)
  r = b.uniq { |x| b.push(x * 10) if x < 10; x % 4 }
  [r, b.items]
end

# ブロックが例外を起こすと uniq も止まる。それまでの呼び出し元の変数の書き換えは残る
def bag_uniq_raise(b)
  calls = 0
  begin
    b.uniq { |x| calls += 1; raise "stop" if x > 2; x }
  rescue RuntimeError
    calls
  end
end

p hash_uniq_zero_next({ 1 => 10, 2 => 20, 3 => 30, 4 => 0 })
p hash_uniq_zero_next({ 7 => 1 })
p hash_uniq_double({ 1 => 3, 2 => 4, 3 => 6, 4 => 7 })
p hash_uniq_add_key({ 1 => 10, 2 => 20 })
begin
  hash_uniq_raise({ 1 => 10, 2 => 20 })
rescue RuntimeError => e
  puts e.message
end
p hash_uniq_add_first({ 1 => 1, 2 => 2, 3 => 3 })
p hash_uniq_add_first({ 1 => 1 })
p bag_uniq_pop(Bag.new([1, 2, 1, 3, 2]))
p bag_uniq_grow(Bag.new([1, 5, 12]))
p bag_uniq_raise(Bag.new([1, 2, 3, 1]))
