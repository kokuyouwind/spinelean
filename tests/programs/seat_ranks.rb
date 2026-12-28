# 本体の定数が作る自分のオブジェクト `NONE = new(0)`、モジュールの `initialize`、別のモジュールの中の同名の定数、入れ子のクラスの名前の表示
# （docs/decisions/2026-12-28-class-body-forms.md）。座席の等級と、その割り増しの料金。
module Priced
  def initialize(yen) = @yen = yen

  def yen = @yen
end

module Seats
  class Rank
    include Priced
    NONE = new(0)
    GREEN = new(1000)

    def total(base) = base + yen
  end
end

module Meals
  def self.menu = Rank
end

p Seats::Rank::NONE.total(500)
p Seats::Rank::GREEN.total(500)
puts Seats::Rank

begin
  p Meals.menu
rescue NameError => e
  puts e.message
end
