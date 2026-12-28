# each が渡す値の数が決まらない Enumerable のクラス（docs/decisions/2026-12-29-block-shapes.md）
class Readings
  include Enumerable

  def initialize(rows) = @rows = rows

  def each
    @rows.each { |row| yield row }
    yield :total, @rows.size
    yield
  end

  def labels = map { |a, b| b ? "#{a}=#{b}" : a.to_s }
end

r = Readings.new([3, [4, 5]])
p r.to_a, r.labels, r.count, r.first, r.first(3)
p r.map { |x| x }, r.map { |*x| x }, r.map { |x, y| [y, x] }
p r.select { |x| x }, r.select { |x, y| y }, r.reject { |x| x }
p r.include?([:total, 2]), r.include?(:total), r.find_index { |x, y| y }, r.find { |x, y| y == 2 }
p r.each_with_object([]) { |x, memo| memo << x }
p r.partition { |x| x.is_a?(Array) }, r.group_by { |x| x.class }
r.each_with_index { |x, i| p [i, x] }
p r.any? { |x, y| y }, r.all? { |x| x }, r.take_while { |x| x }

# 引数をとる each
class Steps
  include Enumerable
  def each(from = 1)
    yield from
    yield from + 1, :next
  end
end
s = Steps.new
p s.map { |x, y| [x, y] }, s.to_a, s.count
s.each(5) { |x, y| p [x, y] }
