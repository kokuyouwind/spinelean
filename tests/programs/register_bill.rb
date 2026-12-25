# 受け取ったブロックを、クラスの関数に & で渡すメソッドの仕様の題材
class Register
  def self.charge(price, count) = yield(price * count)
end

class Shop
  def initialize(fee) = @fee = fee
  def bill(price, count, &rule) = Register.charge(price, count, &rule) + @fee
end

p Shop.new(50).bill(120, 3) { |n| n - 60 }
