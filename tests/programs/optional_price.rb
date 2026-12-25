# 値段のないものを NoMethodError で見分ける（docs/decisions/2026-12-25-missing-methods.md）
class Book
  attr_reader :price

  def initialize(price)
    @price = price
  end
end

def price_or_zero(item)
  item.price
rescue NoMethodError
  0
end

puts price_or_zero(Book.new(120))
puts price_or_zero("memo")
puts price_or_zero(7)
puts price_or_zero(Book.new(35)) + price_or_zero(nil)
