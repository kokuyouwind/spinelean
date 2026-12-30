# to_str と `===` と Comparable を持つクラス。同じ値どうしの `==` は `<=>` を呼ばない
class Tag
  include Comparable
  def to_str = "a"
  def ===(o) = o == 3
  def <=>(o) = 1
end
t = Tag.new
u = t
p "x" + t, t === 3, t == t, t == u, t != u, t == Tag.new
