# 条件の中の def や class_eval のブロックが変えないクラスの、method_defined? と一覧
class Other
  def late = 1 if ARGV.any?
end
class Shape
  def one = 1
  def two = 2 unless method_defined?(:two)
  p method_defined?(:one), method_defined?(:nope)
end
p Shape.instance_methods(false).sort, Shape.new.two
