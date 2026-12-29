# 組み込みのメソッドが、引数や要素に自動で呼ぶメソッド（to_str・to_ary・coerce・method_missing）を、呼ぶ順も含めて比べる
# （docs/decisions/2026-12-29-implicit-names.md）

class Label
  def initialize(text)
    @text = text
  end

  def to_str
    puts "to_str #{@text}"
    @text
  end

  def respond_to_missing?(name, all) = name == :size

  def method_missing(name, *args)
    return @text.size if name == :size

    super
  end
end

class Pair
  def initialize(left, right)
    @left = left
    @right = right
  end

  def to_ary = [@left, @right]
end

class Money
  def initialize(yen)
    @yen = yen
  end

  def coerce(other) = [other, @yen]
end

class Word
  def initialize(text)
    @text = text
  end

  def to_str = @text
end

def join_all(labels) = labels.join("-")

label = Label.new("ab")
puts "x" + label
puts "cabd".index(label)
puts "cabd".delete_prefix(label)
puts label.size
puts "ab" == label
begin
  label.upcase
rescue NoMethodError => e
  puts e.message
end

left, right = Pair.new(1, 2)
p left, right
[Pair.new(3, 4)].each { |a, b| p a + b }
p [[1, 2], [3, 4]].to_h { |a, b| [a, b] }

puts 5 + Money.new(3)
puts join_all([Word.new("p"), "q"])
