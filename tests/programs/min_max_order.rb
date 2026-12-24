# min・max が `<=>` を呼ぶ順（docs/decisions/2026-12-24-eval-small-fixes.md）。変数に入れた配列は `いまの最小 <=> x`、
# `[a, b].min` と直接書いた形は `x <=> いまの最小`。
# minmax・sort・[*xs] があるファイルでは Spinel の順が変わるので、minmax_order_spinel_bugs.rb に分けた
class Noisy
  attr_reader :n
  def initialize(n) = @n = n
  def <=>(o)
    puts "#{n} <=> #{o.n}"
    n <=> o.n
  end
end

class Each
  include Enumerable
  def initialize(xs) = @xs = xs
  def each
    @xs.each { |x| yield x }
    self
  end
end

x = Noisy.new(2)
y = Noisy.new(1)
z = Noisy.new(3)
xs = [x, y, z]
puts xs.min.n
puts xs.max.n
puts [x, y, z].min.n
puts ([x, y, z]).max.n
puts [x, y, z].min { |i, j| i.n <=> j.n }.n
puts Each.new(xs).min.n
puts Each.new(xs).max.n
puts [2, 3].min
puts ["b", "a"].max
a = 5
puts [a, 2].min
