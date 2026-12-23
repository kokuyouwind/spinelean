# case/when の、クラス・nil・変数・正規表現のパターン
class Shape
  def initialize(n) = @n = n
  def n = @n
end

class Square < Shape
end

def kind(v)
  case v
  when Square then "square #{v.n}"
  when Shape then "shape #{v.n}"
  when Integer, Float then "number #{v}"
  when nil then "nil"
  when true, false then "bool"
  when /\Ab+\z/ then "bs"
  when String then "string #{v.size}"
  when Comparable then "comparable"
  else "other"
  end
end

[Square.new(2), Shape.new(3), 4, 1.5, nil, false, "bbb", "abc", [1], { a: 1 }].each { |v| puts kind(v) }

def same?(x, y)
  case x
  when y then "same"
  else "different"
  end
end

puts same?(1, 1), same?(1, 2), same?("a", "a"), same?(3, 1..5), same?("s", String)
