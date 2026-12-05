# 段階95: 状態を変えるブロックの group_by と、Range・include Enumerable の tally・group_by
# group_by・tally は Enumerable の本体が each でブロックを呼び、作業用の Hash に集める。
# ブロックは呼び出し元の変数を書き換え、別の配列に足してよい。

# 呼んだ回数でキーを決める: k 個ずつの組に分ける
def batch_groups(xs, k)
  i = 0
  xs.group_by { |x| i += 1; (i - 1) / k }
end

# 読んだ要素を順に集めながら、2 で割った余りで集める
def group_logged(xs)
  seen = []
  g = xs.group_by { |x| seen << x; x % 2 }
  [g, seen]
end

# Range の tally（どの値も 1 回）
def range_tally(lo, hi)
  (lo..hi).tally
end

# Range を 2 で割った余りで集め、ブロックを呼んだ回数も返す
def range_group_count(lo, hi)
  calls = 0
  g = (lo...hi).group_by { |x| calls += 1; x % 2 }
  [g, calls]
end

# Hash の group_by（組を値で集める）
def hash_group_by_value(h)
  h.group_by { |k, v| v }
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

# include Enumerable のクラスの tally
def trio_tally(t)
  t.tally
end

# include Enumerable のクラスの group_by: 呼んだ回数を数える
def trio_group_count(t)
  calls = 0
  g = t.group_by { |x| calls += 1; x % 2 }
  [g, calls]
end

p batch_groups([5, 6, 7, 8, 9], 2)
p batch_groups([], 3)
p batch_groups([1, 1, 1], 1)
p group_logged([1, 2, 3, 4, 5])
p group_logged([])
p range_tally(3, 6)
p range_tally(5, 4)
p range_group_count(4, 10)
p range_group_count(3, 3)
p hash_group_by_value({ 1 => "a", 2 => "b", 3 => "a" })
p trio_tally(Trio.new(2, 1, 2))
p trio_tally(Trio.new(1.5, -0.0, 0.0))
p trio_group_count(Trio.new(3, 5, 4))
p trio_group_count(Trio.new(-1, 0, 2))
