# クラス変数は、継承したクラスと1つの変数を分け合う（docs/decisions/2026-12-25-class-statements.md）
class Shop
  @@sales = 0

  def self.sell(yen) = @@sales += yen
  def self.close = @@report = @@sales
  def self.report = defined?(@@report) ? @@report : -1
end

class Stand < Shop
  def self.sell_pair(yen) = @@sales = @@sales + yen + yen
end

p Shop.sell(120)
p Stand.sell_pair(80)
p Shop.report
Shop.close
p Shop.report
