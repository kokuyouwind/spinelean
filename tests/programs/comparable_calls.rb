# 段階43: Comparable のメソッドが <=> を呼ぶ回数と順（同じオブジェクトの ==・between? の途中で止まる形）、モジュールの関数の既定引数
class Loud
  include Comparable
  attr_reader :v
  def initialize(v)
    @v = v
  end
  def <=>(other)
    puts "cmp #{@v}"
    return nil unless other.is_a?(Loud)
    @v <=> other.v
  end
end
x = Loud.new(1)
y = Loud.new(2)
z = Loud.new(3)
puts x == x
puts x != x
puts x == y
puts x.between?(y, z)
puts z.between?(x, y)
puts y.clamp(x, z).v
puts x.clamp(x, z).v
puts x == nil

module Fact
  def self.fact(n, acc = 1)
    if n <= 1
      acc
    else
      fact(n - 1, acc * n)
    end
  end
end
puts Fact.fact(10)
begin
  Fact.fact
rescue ArgumentError => e
  puts e.message
end
puts (4611686018427387904 <=> 1)
