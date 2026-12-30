# alias で付けた名前のモジュールのメソッドを呼ぶ super（docs/decisions/2026-12-30-block-and-file-stops.md）

module Track
  def b(n) = "Track#b #{n} #{yield(n)}"
  alias a b
  alias_method :c, :b
end
class Node
  include Track
  def a(n) = "Node " + super
  def c(n) = "Node2 " + super(n + 1) { |x| x * 2 }
end
class Base
  def f(x) = "Base#f #{x}"
  alias g f
end
class Leaf < Base
  def g(x) = "Leaf " + super
  def f(x) = "Leaf2 " + super
end

p Node.new.a(1) { |x| x + 1 }
p Node.new.c(4) { 0 }
p Node.new.b(1) { 1 }
p Leaf.new.g(1), Leaf.new.f(2), Base.new.g(3)
