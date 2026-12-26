# to_ary を書いたクラスのあるファイルで、番号をつけた Enumerator を each で回す形（docs/decisions/2026-12-25-class-value-calls.md）
class Crate
  def initialize(name, count)
    @name = name
    @count = count
  end

  def to_ary = [@name, @count]
end

def weighted(xs)
  sum = 0
  xs.each.with_index(1).each { |x, i| sum += x * i }
  sum
end

crates = [Crate.new("pens", 3), Crate.new("cups", 4)]
crates.each { |name, count| puts "#{name} #{count}" }
p weighted([5, 6, 7])
