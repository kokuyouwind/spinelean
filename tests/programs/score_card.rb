# 段階44: include Enumerable（定理の対象。lean/SpinelSem/Specs/ScoreCard.lean）
class ScoreCard
  include Enumerable

  def initialize(first, second, third)
    @first = first
    @second = second
    @third = third
  end

  def each
    yield @first
    yield @second
    yield @third
    self
  end
end

card = ScoreCard.new(70, 85, 92)
puts card.sum
puts card.max
puts card.include?(85)
p card.select { |s| s >= 80 }
p card.map { |s| s / 10 }
