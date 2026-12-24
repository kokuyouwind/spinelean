# Comparable のオブジェクトを数のパターンで調べる形で、CRuby と Spinel が違うもの（意味論は CRuby に合わせる）
# spinel-bug: reports/2026-12-24-case-when-comparable.md
# Spinel は、プログラムのどこにも `==` がないと、`when 2` で Comparable#== を呼ばずに偽にする。`==` があれば呼ぶ（case_comparable.rb）
class Level
  include Comparable
  attr_reader :n

  def initialize(n)
    @n = n
  end

  def <=>(other)
    other.is_a?(Integer) ? n <=> other : nil
  end
end

def label(x)
  case x
  when 1, 2 then "low"
  when -3 then "negative"
  else "other"
  end
end

puts label(Level.new(2))
puts label(Level.new(-3))
puts label(Level.new(4))

def pattern(x)
  case x
  in 1 | 2 then "low"
  else "other"
  end
end

puts pattern(Level.new(2))
