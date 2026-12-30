# `&:name` で、private のメソッドを要素に呼ぶ（docs/decisions/2026-12-30-class-body-stops.md）

class Item
  def initialize(n) = @n = n
  def open = @n

  private

  def hidden = @n * 2
end

class Own
  def hidden = 5
end

p [Item.new(2), Item.new(1)].map(&:open)
p [Own.new, Own.new].sum(&:hidden)
begin
  p [Item.new(2)].map(&:hidden)
rescue NoMethodError => e
  puts e.message
end
