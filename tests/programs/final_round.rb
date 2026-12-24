# include Enumerable したクラスの継承（定理の対象。lean/SpinelSem/Specs/FinalRound.lean）
class Round
  include Enumerable

  def initialize(first, second)
    @first = first
    @second = second
  end

  def each
    yield @first
    yield @second
    self
  end
end

class FinalRound < Round
  def initialize(first, second, bonus)
    @first = first
    @second = second
    @bonus = bonus
  end

  def each
    yield @first
    yield @second
    yield @bonus
    self
  end

  def total = sum
end

puts Round.new(70, 85).sum
final = FinalRound.new(70, 85, 10)
puts final.sum
puts final.total
puts final.max
p final.map { |s| s / 5 }
