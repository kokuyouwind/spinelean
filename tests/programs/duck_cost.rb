# 尋ねてから呼ぶ（duck typing）。private のメソッドは、尋ねても見えない（docs/decisions/2026-12-24-respond-to.md）
class Card
  def initialize(price) = @price = price
  def cost = @price

  private

  def margin = 5
end

class Gift
  def note = :free
end

# 値段を答えられるものはその値段、ほかは 0
def cost_of(item) = item.respond_to?(:cost) ? item.cost : 0

def card_cost(price) = cost_of(Card.new(price))

def gift_cost = cost_of(Gift.new)

# private の margin は、include_all を真にしたときだけ見える
def margin_seen(price, all) = Card.new(price).respond_to?(:margin, all)

p card_cost(120), gift_cost, cost_of(7), cost_of(nil)
p margin_seen(120, false), margin_seen(120, true)
