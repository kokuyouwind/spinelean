# クラスの値の凍結（docs/decisions/2027-01-01-string-sharing.md）
class Point
  def self.origin = [0, 0]
  def size = 2
end

p Point.frozen?
Point.freeze
p Point.frozen?, Point.origin, Point.new.size
