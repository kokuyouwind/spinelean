# 段階14: yield で呼ばれるブロックの中の return（docs/decisions/2026-12-01-block-return.md）
# ブロックを書いたメソッドから戻る。入れ子のブロック、lambda の中のブロック、トップレベルのメソッドへのブロック、
# return しないで最後まで回ったとき
class Bag
  def initialize(a)
    @a = a
  end

  def each_item
    i = 0
    while i < @a.size
      yield(@a[i])
      i += 1
    end
    99
  end
end

def find_big(b)
  b.each_item { |x| return x if x > 2 }
  -1
end
puts find_big(Bag.new([1, 5, 3]))
puts find_big(Bag.new([1]))

def outer(b)
  r = b.each_item { |x| b.each_item { |y| return x * 10 + y if x + y == 6 } }
  r + 1000
end
puts outer(Bag.new([1, 2, 4, 5]))
puts outer(Bag.new([1]))

def twice(n)
  yield(n) + yield(n + 1)
end

def h(n)
  twice(n) { |x| return x * 2 if x > 3; x }
end
puts h(5)
puts h(2)
puts h(3)

def via_lambda(x)
  l = lambda { |z| Bag.new([z, z + 1]).each_item { |w| return w * 3 if w > 4 }; 99 }
  l.call(x) + 1
end
puts via_lambda(5)
puts via_lambda(1)

def mixed(b)
  [10, 20].each do |k|
    b.each_item { |x| return k + x if x == k / 10 }
  end
  0
end
puts mixed(Bag.new([2, 3]))
puts mixed(Bag.new([5]))
