# BasicObject を継承したクラスの値への、self を使わない instance_exec
class Blank < BasicObject
  def initialize = @x = 0
end

k = 3
b = Blank.new
p b.instance_exec(1, 2) { |*xs| xs }
p b.instance_exec(4) { |a| [a, k].sum }
p b.instance_exec { k }
