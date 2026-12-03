# 段階68: Array の take_while・drop_while と、Enumerator・Range・Hash の drop_while
# 先頭から続く t より大きい数
def over_prefix(xs, t)
  xs.take_while { |x| x > t }
end

# 先頭から続く t より大きい数を捨てた残り
def after_over(xs, t)
  xs.drop_while { |x| x > t }
end

# 先頭から続く正の数を捨てた残り（each の Enumerator の drop_while）
def from_non_positive(xs)
  xs.each.drop_while { |x| x > 0 }
end

# 増えていく区切りのうち、先頭から続く長さ2以上のものを捨てた残り
def runs_from_short(xs)
  xs.slice_when { |a, b| b <= a }.drop_while { |r| r.size >= 2 }
end

# include Enumerable したクラスの drop_while
# （tests/programs/enumerable.rb と同じクラス）
class Trio
  include Enumerable
  attr_reader :a, :b, :c

  def initialize(a, b, c)
    @a = a
    @b = b
    @c = c
  end

  def each
    yield @a
    yield @b
    yield @c
    self
  end
end

p over_prefix([5, 7, 3, 9], 4)
p over_prefix([5, 7], 4)
p over_prefix([], 0)
p after_over([5, 7, 3, 9], 4)
p after_over([1, 2], 0)
p after_over([1, 2], 5)
p from_non_positive([3, 1, 0, 5, -2])
p from_non_positive([4, 2])
p runs_from_short([1, 2, 5, 4, 3, 6])
p runs_from_short([3, 2, 1])
p (1..10).drop_while { |x| x < 4 }
p (1..10).each.drop_while { |x| x.odd? }
p [1, 3, 2, 4, 5].chunk { |x| x.odd? }.drop_while { |r| r[0] }
p({ 1 => 2, 3 => 4, 0 => 1 }.drop_while { |k, v| k < 2 })
p [1, 2, 3].drop_while { |x| nil }
p [1, 2, 3].take_while { |x| :ok }
p Trio.new(1, 5, 2).drop_while { |x| x < 3 }
p Trio.new(1, 5, 2).take_while { |x| x < 3 }
