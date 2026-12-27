# Array を開いて足した size・map は、クラスの木の並びにも届く（docs/decisions/2026-12-28-core-calls-review.md）
class Array
  def size = 40
  def map = 41
end

class A; end
class B < A; end
class C < A; end
p A.subclasses.size, A.subclasses.map(&:name)
