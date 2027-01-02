# Range#each を定義し直したファイルでも、かっこで囲んだ `([x, y]).max` は `[x, y].max` と同じ順に `<=>` を呼ぶ
# （docs/decisions/2027-01-02-walk-literal-order.md）
class Range
  def each
    yield 9
    yield 8
  end
end

class Noisy
  attr_reader :n
  def initialize(n) = @n = n
  def <=>(o)
    puts "#{n} <=> #{o.n}"
    n <=> o.n
  end
end

x = Noisy.new(2)
y = Noisy.new(1)
puts ([x, y]).max.n
puts (([x, y])).min.n
puts [x, y].max.n
xs = [x, y]
puts (xs).max.n
p (1..2).to_a

# モジュールの中の定数と、自分で定義した to_a が返す Range
module M
  R = (1..2)
end

class Box
  attr_reader :values
  def initialize = @values = (1..3)
  def to_a = (1..2)
end
p M::R.to_a
p (M::R).to_a
p M::R.map { |v| v + 1 }
p Box.new.to_a.to_a
p Box.new.values.to_a
