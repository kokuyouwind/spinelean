# 段階93: ブロックなしの Range・Hash・include Enumerable の uniq
# Range と include Enumerable のクラスの uniq は Enumerable#uniq の本体が each で要素を読み、eql? ではじめて出たものを残す。
# Hash の uniq は組の配列 [k, v] を比べるが、キーがどれも違うので組もどれも違い、結果は to_a と同じになる。

def range_uniq(lo, hi)
  (lo..hi).uniq
end

def hash_uniq(h)
  h.uniq
end

class Pile
  include Enumerable

  def initialize(xs)
    @xs = xs
  end

  def each
    @xs.each { |x| yield x }
  end
end

def pile_uniq(xs)
  Pile.new(xs).uniq
end

p range_uniq(1, 4)
p range_uniq(3, 2)
p range_uniq(-1, -1)
p hash_uniq({ 1 => 2, 3 => 2, "a" => nil })
p hash_uniq({ 0.0 => 1, -0.0 => 5, 2.5 => 1 })
p hash_uniq({})
p pile_uniq([1, 2, 1, 3, 3.0, 2])
p pile_uniq([0.0, -0.0, :a, "a", :a, nil, false, nil])
p pile_uniq([])
