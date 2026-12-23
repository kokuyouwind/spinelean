# `when 2` の `2 === obj` は、obj が数でなければ `obj == 2` を呼ぶ（docs/decisions/2026-12-24-case-when-equality.md）
class Celsius
  attr_reader :deg

  def initialize(deg)
    @deg = deg
  end

  def ==(other)
    puts "#{deg} == #{other}"
    other.is_a?(Celsius) ? deg == other.deg : deg == other
  end
end

# 比べるたびに変わるオブジェクト。`when` を1つ調べるごとに1回だけ呼ばれる
class Countdown
  def initialize(n)
    @n = n
  end

  def ==(other)
    @n -= 1
    @n == other
  end
end

def describe(x)
  case x
  when 0 then "freezing"
  when 10, 20 then "mild"
  when 30.5 then "hot"
  when "0" then "text"
  when :none, nil then "nothing"
  when true then "yes"
  when Celsius then "other temperature"
  when 40..50 then "very hot"
  else "unknown"
  end
end

[0, 20, Celsius.new(0), Celsius.new(20), Celsius.new(30.5), Celsius.new(5), "0", nil, :none, true, 45, -1].each do |x|
  puts describe(x)
end

c = Countdown.new(5)
r = case c
    when 5 then "five"
    when 4, 3 then "never"
    when 1 then "one"
    else "gone"
    end
puts r
puts Celsius.new(3) == 3
puts 3 == Celsius.new(3)

# 本体が対象の変数を書き換えても、調べ終わったあとなので影響しない
x = Celsius.new(7)
case x
when 7 then x = 8
when 8 then x = 9
end
puts x
