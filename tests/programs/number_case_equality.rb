# 数の `===` は、相手が数でなければ相手の `==` を呼ぶ（docs/decisions/2026-12-24-number-case-equality.md）。
# 変数に入れた数のパターンと、パターンを引数にとるメソッドで確かめる
class Celsius
  attr_reader :deg

  def initialize(deg)
    @deg = deg
  end

  def ==(other)
    puts "#{deg} == #{other}"
    deg == other
  end
end

class Level
  include Comparable
  attr_reader :n

  def initialize(n)
    @n = n
  end

  def <=>(other)
    other.is_a?(Integer) || other.is_a?(Float) ? n <=> other : nil
  end
end

n = 2
f = 2.0
c = Celsius.new(2)
l = Level.new(2)

puts [c, 3].any?(n)
puts [c].all?(2)
puts [c].none?(3)
puts [c, 3].one?(f)
puts [l].any?(n)
puts [l, 2].all?(f)
puts [c, 1, 2].grep(n).size
puts [c, 1, 2].grep_v(3).size
puts [l, 1, 2].include?(n)
puts [1, 2].include?(l)
puts [l, 3].count(2)
puts [[l, 1]].assoc(n).size

def pin(x, n)
  case x
  in ^n then "pinned"
  in String | 3 then "other pattern"
  else "none"
  end
end

[c, Celsius.new(3), l, Level.new(3), 2, 2.0, "a", nil].each { |x| puts pin(x, n) }

def pick(x, n)
  case x
  when 5, n then "first"
  when String, 3 then "second"
  else "none"
  end
end

[c, Celsius.new(3), l, Level.new(3), Celsius.new(7), 2, "a", nil].each { |x| puts pick(x, n) }

# 数どうしと、`==` を定義していない値
puts n === 2
puts n === 2.0
puts f === 2
puts f === Rational(4, 2)
puts n === "2"
puts f === "2"
puts [1, 2, 2.0].grep(n).size
puts [1, 2, 2.0].grep_v(f).size
