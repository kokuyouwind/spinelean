# Struct のクラスのメソッド（docs/decisions/2026-12-24-record-class-methods.md）。税込みの値段を作る。
# 仕様は lean/SpinelSem/Specs/TaxPrice.lean
Price = Struct.new(:yen, :tax) do
  def self.with_tax(yen) = new(yen, yen / 10)

  def total = yen + tax
end

def pay(yen) = Price.with_tax(yen).total

p Price.with_tax(500)
p pay(500), pay(1234), pay(0)
