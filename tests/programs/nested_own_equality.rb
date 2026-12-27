# 配列・Hash・Struct に入れたオブジェクトの、定義した `==`（docs/decisions/2026-12-27-object-identity.md）
class Key
  attr_reader :n

  def initialize(n) = @n = n

  def ==(other)
    puts "#{n} == #{other.is_a?(Key) ? other.n : other.inspect}"
    other.is_a?(Key) && n == other.n
  end

  def inspect = "K#{n}"
end

Pair = Struct.new(:a, :b)

one = Key.new(1)
p [one, Key.new(2)] == [one, Key.new(2)]
p [Key.new(1), Key.new(2)] != [Key.new(3), Key.new(2)]
p({ a: Key.new(1) } == { a: Key.new(1) })
p Pair.new(Key.new(1), 2) == Pair.new(Key.new(1), 2)
p [[one], 3].include?([Key.new(1)]), [[one], [Key.new(2)]].index([Key.new(2)])
p [[one, 5]].assoc(Key.new(1)), { a: one }.key(Key.new(1))
xs = [[Key.new(4)], 4]
p xs.delete([Key.new(4)]), xs
p one == one
p [1] == Key.new(1)
case [Key.new(7)]
when [Key.new(8)] then puts "eight"
when [Key.new(7)] then puts "seven"
end

# `==` が、後で比べる中の配列を書き換える
class Filler
  def initialize(row) = @row = row

  def ==(other)
    @row[0] = [other]
    false
  end
end

row = [[0], :found]
p [[[Filler.new(row)]], row].assoc([7])

class Setter
  def initialize(row) = @row = row

  def ==(other)
    @row[0] = other
    false
  end
end
line = [1, :found]
p [[Setter.new(line)], line].assoc(7)
