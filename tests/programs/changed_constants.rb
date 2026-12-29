# 値の変わる定数（docs/decisions/2026-12-29-short-forms.md）
RATE = 10
RATE += 5
def rate = RATE
p RATE, rate

module Shop
  LIMIT = nil
  TAX = 8
  def self.limit = LIMIT
end
p Shop.limit
Shop::LIMIT ||= 3
Shop::TAX *= 2
first, Shop::LIMIT = [1, Shop::LIMIT + 1]
p [first, Shop.limit, Shop::TAX]

NAME = "a"
begin
  NAME += nil
rescue TypeError => e
  p e.message
end
NAME &&= NAME + "b"
p NAME
p NAME.then { |n| [n, (NAME = 5), NAME] }
