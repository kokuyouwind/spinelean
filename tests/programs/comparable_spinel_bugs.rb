# 段階43: Comparable で CRuby と Spinel が違う形（意味論は CRuby に合わせる）
# spinel-bug: reports/2026-12-02-integer-eq-comparable-reverse.md
# Spinel は Integer#== の右辺が Comparable のオブジェクトでも右辺の == を呼ばず、clamp の引数の数の誤りが NoMethodError になる（reports/2026-12-02-comparable-clamp-arity.md も）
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
puts 1 == x
puts 1 != x
begin
  x.clamp(1, 2, 3)
rescue ArgumentError => e
  puts e.message
end
begin
  x.clamp
rescue ArgumentError => e
  puts e.message
end
