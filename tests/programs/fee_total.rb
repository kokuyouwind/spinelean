# 数と自作の値の足し算。`3 + fee` は、fee の coerce が返した2つの値で計算し直す（docs/decisions/2026-12-24-implicit-conversions-2.md）
class Sen
  attr_reader :count

  def initialize(count) = @count = count
  # 1円は100銭
  def coerce(yen) = [Sen.new(yen * 100), self]
  def +(other) = Sen.new(@count + other.count)
end

def total(price, fee) = price + fee

p total(3, Sen.new(50)).count
p total(Sen.new(20), Sen.new(50)).count
p total(3, 4)
