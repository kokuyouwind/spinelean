# 自作のメソッドの inspect・source_location と、キーワードのあるメソッドの super_method（docs/decisions/2026-12-25-method-places.md）
class Base
  attr_accessor :v
  def area(w, h = 2, *rest, scale:, unit: "m", **opts, &blk) = [w, h, unit]
  def cost(n, rate: 2) = n * rate
  def self.make(a) = a
  alias size area
end

class Child < Base
  def cost(n, rate: 5) = [:child, super]
end

def helper(x) = x

c = Child.new
p c.method(:area), c.method(:cost), c.method(:v), c.method(:v=), c.method(:size)
p Child.method(:make), method(:helper), Base.instance_method(:cost)
p c.method(:cost).unbind
p c.method(:cost).source_location, method(:helper).source_location
m = c.method(:cost)
p m.call(3), m.call(3, rate: 7), m.super_method.call(3), m.super_method.call(3, rate: 7)
p m.super_method, m.super_method.super_method
puts "in #{__FILE__}"
puts "started here" if __FILE__ == $0
