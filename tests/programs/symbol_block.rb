# 組み込みのメソッドに &:sym で渡す Symbol（docs/decisions/2026-12-08-symbol-block.md）

class Money
  include Comparable
  attr_reader :cents

  def initialize(cents)
    @cents = cents
  end

  def <=>(other)
    cents <=> other.cents
  end
end

wallet = [Money.new(300), Money.new(120), Money.new(450)]
p wallet.sort.map(&:cents)
p wallet.sum(&:cents)
p wallet.max_by(&:cents).cents
p wallet.sort_by(&:cents).map(&:cents)

words = ["spinel", "lean", "go"]
p words.map(&:upcase)
p words.sort_by(&:size)
p words.group_by(&:size)

nums = [3, 8, 5, 6]
p nums.select(&:even?)
p nums.reject(&:even?)
p nums.count(&:odd?)
p nums.partition(&:odd?)
p nums.any?(&:zero?)
p nums.all?(&:odd?)
p nums.find(&:even?)
p nums.inject(&:+)
p nums.reduce(1, &:*)
p (1..5).map(&:to_s)
p (1..5).min_by(&:-@)
p [[1, 2], [3, 4]].map(&:sum)
p 3.times.map(&:to_s)
