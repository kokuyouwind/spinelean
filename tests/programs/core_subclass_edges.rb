# Array・String を継承したクラスの、配列でない値の `super(*x)` と、呼ばれない to_ary（docs/decisions/2026-12-27-core-inheritance-review.md）
class Row < Array
  def initialize(size) = super(*size)
end

p Row.new(nil), Row.new(3), Row.new([2, 5])

class Name < String
  def initialize(*given) = super(*given)
  def shout = upcase
end

p Name.new, Name.new("ab").shout

class Row < Array; end
row = Row.new([1, 2])
row = row
p row.instance_eval { size }
