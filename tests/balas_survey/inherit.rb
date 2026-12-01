class Shape
  def area
    0
  end
  def describe
    "area=#{area}"
  end
end
class Square < Shape
  def initialize(s)
    @s = s
  end
  def area
    @s * @s
  end
end
puts Square.new(3).describe
