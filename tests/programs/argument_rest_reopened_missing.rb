# 開き直した組み込みのクラスを継承して method_missing を定義したクラス。元のメソッドは method_missing に行かない（docs/decisions/2027-01-01-argument-rest-stops.md）
class String
  def shout = upcase + "!"
end

class Quiet < String
  def method_missing(name, *args) = "mm #{name} #{args}"
end

q = Quiet.new("abc")
p q.shout, q.length, q.zork(1), q.upcase

class Array
  def second = self[1]
end

class Bag < Array
  def method_missing(name, *args) = [name, args]
end

b = Bag.new
b << 1
b.push(2)
p b.length, b.second, b.first, b.foo(3)
