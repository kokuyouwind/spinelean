# クラスやモジュールが定義した `===` を、when・in・any? などが呼ぶ（docs/decisions/2026-12-24-array-pack.md）

class Even
  def self.===(x) = x.is_a?(Integer) && x.even?
end

class Prefix
  def initialize(s) = @s = s
  def ===(x) = x.is_a?(String) && x.start_with?(@s)
end

class Plain
end

ab = Prefix.new("ab")
plain = Plain.new

[4, 5, "abc", "xbc", nil, plain].each do |v|
  r = case v
      when Even then :even
      when ab then :ab
      when plain then :same
      when Integer, String then :other
      end
  p r
end

p Even === 3, ab === "abacus", plain === plain, plain === Plain.new, Plain === plain
p ["x", "ab"].any?(ab), ["ab", "x"].all?(ab), ["ab", "abc"].all?(ab), ["ab", "abc"].one?(ab), ["x", 1].none?(ab)
p [1, 2, 3, 4].grep(Even), ["ab", "b", 3].grep_v(ab)

case ["abc", 6]
in [^ab, Even => n]
  p n
end
case 7
in Even then puts "even"
in Integer then puts "odd"
end
