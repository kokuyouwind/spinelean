# Enumerator.new のあるファイルの、to_enum を返す each の next（docs/decisions/2026-12-30-block-and-file-stops.md）

class Pair
  include Enumerable
  def each
    return to_enum(:each) unless block_given?

    yield 1
    yield 2
    self
  end
end

p Pair.new.each.next
e = Pair.new.each
p [e.take(1), e.drop(1), e.first(2)]
g = Enumerator.new { |y| y << 4; y << 5; y << 6 }
p [g.take(2), g.drop(2)]
