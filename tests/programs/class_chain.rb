# x.class・equal? を使うメソッドの仕様（docs/decisions/2026-12-22-class-values.md）
# 仕様は lean/SpinelSem/Specs/ClassChain.lean

class Counter
  def initialize(n)
    @n = n
  end

  # n を k だけ増やして自分を返す
  def add(k)
    @n += k
    self
  end

  def total
    @n
  end
end

# 値のクラスの名前
def kind_of_value(v)
  v.class.name
end

# add が自分を返すこと（c.add(j).add(k) は c を2回書き換える）
def chained?(c, k)
  c.add(k).equal?(c)
end

c = Counter.new(1)
puts chained?(c, 2)
puts c.add(3).add(4).total
puts Counter.new(1).equal?(c)
puts kind_of_value(1), kind_of_value("a"), kind_of_value(nil), kind_of_value([1]), kind_of_value(c)
