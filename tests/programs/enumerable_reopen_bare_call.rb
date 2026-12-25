# 開き直した Enumerable を include したクラスから、受け手を書かずに Enumerable のもとのメソッドを呼ぶ
module Enumerable
  def twice = map { |x| x * 2 }
end

class Heights
  include Enumerable

  def each
    yield 3
    yield 1
    self
  end

  def lowest = min_by { |x| x }
  def doubled = twice
end

p Heights.new.lowest
p Heights.new.doubled
