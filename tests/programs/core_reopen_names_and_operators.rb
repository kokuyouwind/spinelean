# 計算した名前で呼ぶ形・引数のない演算子・トップレベルの同じ名前の def があるファイルの開き直し（docs/decisions/2026-12-30-core-reopen-more.md）

class Object
  def acts_like?(kind) = respond_to?(:"acts_like_#{kind}?")
end

class Clock
  def acts_like_time? = true
end

p Clock.new.acts_like?(:time), 3.acts_like?(:time), "s".acts_like?(:date)

class Float
  def -@ = :negated
end

class Integer
  def ~ = [:inverted, self]
end

x = 1.5
p(-x, -1.5, ~3, ~x.to_i, 2 - x)

def label(a) = "top #{a}"

class String
  def label(a) = "string #{a}"
end

p label(1), "s".label(2)
begin
  3.label(4)
rescue NoMethodError => e
  puts e.message
end
