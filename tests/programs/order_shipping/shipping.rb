# 送料（order_shipping.rb が読み込む）
FREE_FROM = 5000

def shipping_fee(subtotal)
  subtotal >= FREE_FROM ? 0 : 600
end

puts shipping_fee(100) if __FILE__ == $0
