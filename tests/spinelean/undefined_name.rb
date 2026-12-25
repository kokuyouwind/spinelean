# 定義の見つからない名前は、例外を起こすプログラムとして読む。check は名前と行を警告し、終了ステータスは 0 のまま
class Order
  def initialize(price) = @price = price
  def total = @price + taxx
  def label = titel(@price)
end

order = Order.new(100)
puts order.label if order.nil?
begin
  puts order.total
rescue NameError => e
  puts e.message
end
puts [1, 2].sum { |x| x * ratio } if order.nil?
