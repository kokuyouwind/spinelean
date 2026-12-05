# 段階91: 状態を変えるブロックを渡す Range・Hash・include Enumerable の uniq
# Range・Hash と include Enumerable のクラスの uniq は Enumerable#uniq の本体が each でブロックを呼ぶ。
# ブロックは呼び出し元の変数を書き換え、出力し、別の配列に足す。受け手は書き換えない。

# 呼んだ回数でキーを決める: k 個ずつの組の先頭だけが残る
def range_batch_heads(lo, hi, k)
  i = 0
  (lo..hi).uniq { |x| i += 1; (i - 1) / k }
end

# 3 で割った余りではじめて出た要素を残し、ブロックを呼んだ回数も返す
def range_uniq_mod_count(lo, hi)
  calls = 0
  r = (lo...hi).uniq { |x| calls += 1; x % 3 }
  [r, calls]
end

# 値ではじめて出た組を残し、読んだキーを順に集める
def hash_uniq_seen(h)
  seen = []
  r = h.uniq { |k, v| seen << k; v }
  [r, seen]
end

# 出力しながら、呼んだ回数を 2 で割った商で組を残す
def hash_uniq_logged(h)
  n = 0
  h.uniq do |k, v|
    puts "#{k}=#{v}"
    n += 1
    n / 2
  end
end

class Trio
  include Enumerable

  def initialize(a, b, c)
    @a = a
    @b = b
    @c = c
  end

  def each
    yield @a
    yield @b
    yield @c
  end
end

# include Enumerable のクラスの uniq: 呼んだ回数を数える
def trio_uniq_count(t)
  calls = 0
  r = t.uniq { |x| calls += 1; x % 2 }
  [r, calls]
end

p range_batch_heads(1, 7, 3)
p range_batch_heads(5, 6, 1)
p range_uniq_mod_count(4, 10)
p range_uniq_mod_count(3, 3)
p range_uniq_mod_count(7, 8)
p hash_uniq_seen({ 1 => "a", 2 => "b", 3 => "a", 4 => "c" })
p hash_uniq_seen({ "x" => 1, "y" => 1 })
p hash_uniq_seen({ 5 => nil })
p hash_uniq_logged({ 1 => 10, 2 => 20, 3 => 30, 4 => 40 })
p trio_uniq_count(Trio.new(3, 5, 4))
