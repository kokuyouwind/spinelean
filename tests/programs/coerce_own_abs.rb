# 数の演算子の右辺が、coerce を持つ値を返す自作の abs の形（docs/decisions/2026-12-24-implicit-conversions-2.md）

class C
  def coerce(x) = [x, 2]
  def abs = self
end
p(3 + C.new.abs)
