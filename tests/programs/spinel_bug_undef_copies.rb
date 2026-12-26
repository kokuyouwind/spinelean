# spinel-bug: reports/2026-12-24-undef-operators.md
# `undef dup` のあるファイルの、ほかのクラスの `dup`・`clone`（docs/decisions/2026-12-27-class-bodies.md）
class Token
  def initialize(id) = @id = id
  attr_reader :id
  undef dup
end

class Basket
  def initialize(items) = @items = items
  attr_reader :items
  def initialize_copy(other) = @items = other.items.dup
end

a = Basket.new([1])
b = a.dup
b.items << 2
p a.items, b.items
p Token.new(3).clone.id
begin
  Token.new(4).dup
rescue NoMethodError
  puts "no dup"
end
