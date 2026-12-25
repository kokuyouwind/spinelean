# 複数のファイルに分けたプログラム: 送料の決まりを order_shipping/shipping.rb に置く
require_relative "order_shipping/shipping"

def order_total(subtotal)
  subtotal + shipping_fee(subtotal)
end

if __FILE__ == $0
  puts order_total(1200)
  puts order_total(4999)
  puts order_total(5000)
end
