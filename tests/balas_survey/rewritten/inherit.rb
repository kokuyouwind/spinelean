def describe(area)
  "area=#{area}"
end
class Square
  def initialize(s)
    @s = s
  end
  def area
    @s * @s
  end
end
puts describe(Square.new(3).area)
