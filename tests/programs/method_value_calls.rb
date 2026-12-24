# メソッドの値を呼ぶ形: 演算子と代入の名前、組み込みのメソッド、キーワード、実行時に決まる名前
module Loud
  def say(s) = "#{s}!"
end

class Base
  include Loud
  def cost(n) = n * 2
  def +(o) = "plus #{o}"
  def size=(n)
    @size = n
  end
  def size = @size
end

class Sale < Base
  def cost(n) = n - 1
  def tag(name, len: 3, pad: "-") = name[0, len] + pad
  alias price cost
end

s = Sale.new

# 演算子・代入
puts s.method(:+).call(1)
s.method(:size=).call(7)
p s.size, s.method(:size=).name

# 組み込みのメソッド
m = 5.method(:+)
p m.call(3), m.arity, m.owner, m.name, m.receiver
p [3, 1, 2].method(:push).arity, "ab".method(:upcase).call
up = "ab".method(:upcase).unbind
p up.bind("xyz").call
p String.instance_method(:reverse).bind_call("abc")

# キーワード
t = s.method(:tag)
p t.call("hello"), t.call("hello", len: 2, pad: "+"), t.arity, t.parameters

# 実行時に決まる名前
%i[cost say].each { |name| p s.method(name).call(4) }
