# 送料の見積もり。`super` に書いたブロックの中から、受け取った `&fee` を呼ぶ形（docs/decisions/2026-12-25-block-arguments.md）
class Shipping
  def quote(price, &fee) = fee.call(price)
end

class GiftShipping < Shipping
  def quote(price, &fee) = super(price) { |x| fee.call(x) + 300 }
end

def total(shipping, price) = shipping.quote(price) { |x| x / 10 }

p total(Shipping.new, 1000)
p total(GiftShipping.new, 1000)
