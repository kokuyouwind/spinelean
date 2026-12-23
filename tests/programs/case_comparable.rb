# Comparable を include したクラスのオブジェクトも、`when 2`・`in 2`・`2 === obj` で `<=>` を呼んで比べる
# （docs/decisions/2026-12-24-case-when-equality.md）。
# Spinel は、プログラムのどこかで `==` を書いていないと `<=>` を呼ばない（case_comparable_spinel_bugs.rb）。下の `Level.new(1) == 1` はそのため
class Level
  include Comparable
  attr_reader :n

  def initialize(n)
    @n = n
  end

  def <=>(other)
    puts "#{n} <=> #{other}"
    if other.is_a?(Integer)
      n <=> other
    elsif other.is_a?(Level)
      n <=> other.n
    end
  end
end

puts Level.new(1) == 1

def label(x)
  case x
  when 1, 2 then "low"
  when 3 then "middle"
  when "high" then "text"
  when :top then "symbol"
  else "other"
  end
end

[1, 3, Level.new(2), Level.new(3), Level.new(9), "high", :top, nil].each { |x| puts label(x) }

def pattern(x)
  case x
  in 1 | 2 then "low"
  in [3] then "middle in an array"
  in Integer | Level then "other"
  end
end

[1, 5, Level.new(2), Level.new(5), [Level.new(3)]].each { |x| puts pattern(x) }
