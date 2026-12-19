# 値オブジェクトを式展開した文字列はアドレスを含むので意味論の対象外（check が理由と行を知らせる）。
# p obj そのものは決まったアドレスで書ける（docs/decisions/2026-12-19-user-inspect.md）
class Point
  attr_reader :x
  def initialize(x)
    @x = x
  end
end

p Point.new(1)
p "#{Point.new(2)}"
