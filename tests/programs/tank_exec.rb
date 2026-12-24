# instance_exec を使うメソッドの仕様の題材: ブロックの中の @level は、受け手の Tank のもの
class Tank
  def initialize(level)
    @level = level
  end
end

def filled(tank, k)
  tank.instance_exec(k) { |x| @level * x + 1 }
end

p filled(Tank.new(5), 3)
p filled(Tank.new(-2), 10)
