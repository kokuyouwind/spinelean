# 組み込みの then と、同じ名前の自作の then を、同じ呼び出しから呼ぶメソッドの仕様の題材
class Coupon
  def initialize(price) = @price = price
  def then(&rule) = rule.call(@price - 30)
end

def with_tax(v) = v.then { |n| n + n / 10 }

p with_tax(200), with_tax(Coupon.new(130))
