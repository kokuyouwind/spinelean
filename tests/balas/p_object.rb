# 段階28: 値オブジェクトの p は inspect がアドレスを含むので意味論の対象外（check が理由と行を知らせる）
class Point
  attr_reader :x
  def initialize(x)
    @x = x
  end
end

p 1
p Point.new(2)
