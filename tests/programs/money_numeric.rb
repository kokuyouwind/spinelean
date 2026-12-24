# Numeric を継承したクラス。`positive?` と `abs` は Numeric のもので、中でこのクラスの `<=>` と `-@` を呼ぶ
class Money < Numeric
  attr_reader :cents

  def initialize(cents)
    @cents = cents
  end

  def <=>(other)
    @cents <=> (other.is_a?(Money) ? other.cents : other)
  end

  def +(other)
    Money.new(@cents + other.cents)
  end

  def -@
    Money.new(-@cents)
  end
end

debt = Money.new(-250)
fee = Money.new(30)
p (debt + fee).cents
p debt.abs.cents
p debt.positive?, fee.positive?
p debt < fee, debt < 0
p [fee, debt].min.cents
p debt.is_a?(Numeric), debt.is_a?(Integer)
