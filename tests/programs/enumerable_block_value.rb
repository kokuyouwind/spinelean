# spinel-bug: reports/2026-12-24-enumerable-block-value.md
# include Enumerable したクラスの each が yield の値を使う形。値は、each_with_index・each_with_object・each_slice・each_cons では
# 利用者のブロックの値、to_h では作っている Hash、ほかのメソッドでは nil（docs/decisions/2026-12-24-enumerable-block-value.md）
class Shown
  include Enumerable
  def each = (p yield(1); p yield(2); p yield(3))
end

# ほかのオブジェクトの each を回すクラス
class Relay
  include Enumerable
  def initialize(inner) = @inner = inner
  def each = @inner.each { |x| yield x }
end

[Shown.new, Relay.new(Shown.new)].each do |s|
  p s.to_a
  p s.sort
  p s.map { |x| x * 2 }
  p s.select { |x| x > 1 }
  p s.reject { |x| x > 1 }
  p s.partition { |x| x > 1 }
  p s.take_while { |x| x < 3 }
  p s.drop_while { |x| x < 2 }
  p s.find { |x| x > 2 }
  p s.include?(2)
  p s.count
  p s.sum
  p s.min
  p s.inject { |a, b| a + b }
  p s.first(2)
  p s.any? { |x| x > 1 }
  p s.all?(Integer)
  p s.min_by { |x| -x }
  p s.sort_by { |x| -x }
  p s.group_by { |x| x % 2 }
  p s.tally
  p s.uniq
  p s.to_h { |x| [x, x] }
  p s.flat_map { |x| [x, x] }
  p s.zip([4, 5])
  p s.minmax
  s.each_entry { |x| [:entry, x] }
  s.reverse_each { |x| [:reverse, x] }
  s.each_with_index { |x, i| [:index, x, i] }
  p s.each_with_object([]) { |x, m| m << x; [:object, x] }
  s.each_slice(2) { |xs| [:slice, xs] }
  s.each_cons(2) { |xs| [:cons, xs] }
end
