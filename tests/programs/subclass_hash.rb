# Hash を継承したクラス（docs/decisions/2026-12-23-core-class-rewrite.md）
class Counts < Hash
  def add(k)
    self[k] = fetch(k, 0) + 1
    self
  end
end
c = Counts.new
c.add(:a).add(:b).add(:a)
p c, c.size, c.is_a?(Counts), {}.is_a?(Counts)
