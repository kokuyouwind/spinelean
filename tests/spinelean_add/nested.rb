# bin/spinelean add --by-spec の確認用（harness/spinelean_add_check.rb）。呼び出しが式の中に入れ子になった文
# （`p.add(q).sum`・`sq(3) + 1`・`sq(sq(2))`・文字列の式展開の中の呼び出し）も、文の中の呼び出しごとの仕様
# （Call<i>_<j>。j は評価の順）から文の仕様が自動で出る（段階31）。ひな形を埋めた例は tests/spinelean_add/SpineleanNested.hand.lean

class Point
  attr_reader :x, :y

  def initialize(x, y)
    @x = x
    @y = y
  end

  def add(o)
    Point.new(@x + o.x, @y + o.y)
  end

  def sum
    @x + @y
  end
end

def sq(x)
  x * x
end

puts Point.new(1, 2).add(Point.new(3, 4)).sum
y = sq(3) + 1
puts sq(sq(2)) - y
puts "#{sq(y)} and #{y}"
