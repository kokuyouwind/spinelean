# 数の `===` にオブジェクトを渡す形で、CRuby と Spinel が違うもの（意味論は CRuby に合わせる）
# spinel-bug: reports/2026-12-24-number-case-eq-object.md
# Spinel は、`2.0 === obj` をいつも偽に、`2 === obj` を NotImplementedError にする
class Level
  def initialize(n)
    @n = n
  end

  def ==(other)
    @n == other
  end
end

class Zero
  def ==(other)
    0
  end
end

puts 2.0 === Level.new(2)
puts 2.0 === Zero.new
puts 3.0 === Level.new(2)
puts 2 === Level.new(2)
