# 何とでも等しいと答える `==` を持つオブジェクトの clone（値の種類を調べる `x == true` が、自分の == を呼んでいた）
class Any
  def ==(o) = true
  def twin = clone.equal?(self)
end

a = Any.new
p a.clone.equal?(a), a.dup.equal?(a), a.twin
