# `&` で渡す値: 自作のメソッドに渡す Symbol・Symbol を入れた変数・Method・Hash、2つの値を渡される Symbol、名前が実行時に決まる select、
# Proc にできない値（docs/decisions/2026-12-25-block-arguments.md）
class Order
  attr_reader :price

  def initialize(price, gift)
    @price = price
    @gift = gift
  end

  def gift? = @gift
end

class Basket
  def initialize(orders) = @orders = orders
  def pick(&rule) = Basket.new(@orders.select(&rule))
  def prices = @orders.map(&:price)
end

def pick(list, &rule) = list.select(&rule)
def fold(list, &rule) = list.inject(&rule)
def run(list, name, &rule) = list.public_send(name, &rule)
def double(n) = n * 2

orders = [Order.new(500, true), Order.new(800, false), Order.new(1200, true)]
p Basket.new(orders).pick(&:gift?).prices
p Basket.new(orders).pick { |o| o.price > 700 }.prices
p pick([1, 2, 3], &:odd?), pick({ a: 1, b: 2 }) { |_, v| v > 1 }
p fold([1, 2, 3], &:+), fold([[1], [2]], &:concat)

[:odd?, :even?].each { |name| p pick([1, 2, 3], &name) }
twice = method(:double)
p run([1, 2, 3], :map, &twice), run([1, 2, 3], :select, &:odd?)

begin
  pick([1, 2], &5)
rescue TypeError => e
  puts e.message
end
