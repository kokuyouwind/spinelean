# `Range#each` と、同じメソッドを2回定義し直したファイルの仕様（docs/decisions/2026-12-25-range-walk.md）
class Range
  def width = self.end - self.begin
end

puts (1..3).sum
puts (2..9).width

class Range
  def width = self.end - self.begin + 1

  def each
    yield first
    yield last
    self
  end
end

ends = 0
(2..9).each { |x| ends += x }
puts ends
puts (2..9).width
p (2..9).to_a
