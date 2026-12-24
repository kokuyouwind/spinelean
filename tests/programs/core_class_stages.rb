# 組み込みのクラスを何度かに分けて開く形・クラスのメソッド・respond_to?・ブロックを渡す super（docs/decisions/2026-12-24-core-class-stages.md）
class String
  def shout = upcase + "!"
  def self.repeat(s, n = 2) = s * n
  def self.twice(s) = self.repeat(s) + repeat(s, 1)
end

s = String.new("abc")
puts s.shout, String.repeat("ab"), String.twice("x")
words = ["a", "b"]
p words.respond_to?(:second), words.first

class Array
  def self.pair(x) = new(2, x)
  def self.build
    out = []
    yield out
    out
  end

  def second = self[1]
  def first = [:first, self[0]]
end

p words.respond_to?(:second), 5.respond_to?(:second), s.respond_to?(:shout)
p Array.pair(:z), Array.build { |a| a << 1 << 2 }
p words.second, words.first, (1..3).first(1)

class NilClass
  def second = :none
end

p [words, nil].map(&:second)

class Row < Array
  def select = [:row, super { |x| yield(x) }]
  def push(*xs) = super
  def to_label = "row#{size}"
end

r = Row.new([1, 2])
p r.select { |x| x > 1 }, r.push(3, 4), r.class, words.class
p r.to_label, r.second

class Name < String
  def shout = "name:" + super
end

n = Name.new("bob")
puts n.shout, s.shout
p n.to_str.class, n.class

class Object
  def tag = "object"
end

p [1, "a", nil, r].map { |v| v.tag }
