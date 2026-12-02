# 段階43: モジュールの関数と include Comparable（定理の対象。lean/SpinelSem/Specs/MoneyClamp.lean）
module Units
  CENTS = 100

  def self.cents(yen)
    yen * CENTS
  end
end

class Money
  include Comparable
  attr_reader :cents

  def initialize(cents)
    @cents = cents
  end

  def <=>(other)
    @cents <=> other.cents
  end
end

lo = Money.new(Units.cents(1))
hi = Money.new(Units.cents(5))
puts Money.new(Units.cents(3)).clamp(lo, hi).cents
puts Money.new(Units.cents(9)).clamp(lo, hi).cents
puts Money.new(50).between?(lo, hi)
puts lo < hi
