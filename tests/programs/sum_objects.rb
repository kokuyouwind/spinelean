# 自作の `+` を持つオブジェクトの sum（docs/decisions/2026-12-24-value-ops.md）
class Coin
  attr_reader :n
  def initialize(n) = @n = n
  def +(other) = Coin.new(@n + other.n)
end
p [Coin.new(5), Coin.new(7)].sum(Coin.new(1)).n
p [Coin.new(2), Coin.new(3)].sum(Coin.new(0)) { |c| c + c }.n
