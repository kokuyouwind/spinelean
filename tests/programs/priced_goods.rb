# モジュールのメソッドの中の super（docs/decisions/2026-12-24-super-inheritance.md）。SaleGoods の値段は、
# Taxed#price → Discounted#price → Goods#price の順に super でたどる。

module Discounted
  def price(n) = super - 50
end

module Taxed
  def price(n) = super * 110 / 100
end

class Goods
  def price(n) = n * 100
end

class SaleGoods < Goods
  include Discounted
  include Taxed
end

def total(a, b) = SaleGoods.new.price(a) + Goods.new.price(b)

puts SaleGoods.new.price(1)
puts SaleGoods.new.price(12)
puts Goods.new.price(12)
puts total(3, 4)
