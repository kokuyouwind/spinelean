# 演算子を定義するクラスの仕様（docs/decisions/2026-12-23-library-rewrite.md）
class Money
  attr_reader :yen

  def initialize(yen)
    @yen = yen
  end

  def +(other) = Money.new(@yen + other.yen)
end

def total(a, b)
  a + b
end

puts total(Money.new(120), Money.new(80)).yen
puts total(3, 4)
