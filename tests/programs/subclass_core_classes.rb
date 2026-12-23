# 組み込みのクラスを継承したクラス（docs/decisions/2026-12-23-core-class-rewrite.md）
class Stack < Array
  def top = last
  def [](i) = i == :top ? top : super(i)
  def push2(x)
    push(x)
    push(x)
  end
end
class Name < String
  def shout = upcase + "!"
end
class Big < Stack
  def top = "big#{super}"
end
s = Stack.new([1, 2])
p s.top, s[:top], s[0], [5, 6][1], s
s.push2(9)
p s, s.class, s.is_a?(Stack), s.is_a?(Array), [1].is_a?(Stack)
p Name.new("ab").shout, Name.new("q").to_s.class
b = Big.new
b.push2(3)
p b.top, b.dup.class, b.map { |x| x }.class
p s.dup.is_a?(Stack), s.to_a.class, s == [1, 2, 9, 9]
