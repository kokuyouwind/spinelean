# 継承したクラスもあるときの、開いた Array の @tag
class Stack < Array
  def top = [last, @tag]
end
class Array
  attr_accessor :tag
  def bump = (@n ||= 0; @n += 1)
end
a = [1]
s = Stack.new([2])
a.tag = :a
s.tag = :s
a.bump
p a.tag, s.top, a.bump, s.bump, [3].tag
