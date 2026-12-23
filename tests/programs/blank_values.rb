# 組み込みのクラスを開いて足したメソッドの仕様（docs/decisions/2026-12-23-core-class-rewrite.md）
class Object
  def blank? = false
end

class NilClass
  def blank? = true
end

class Array
  def blank? = empty?
end

def or_default(x, d) = x.blank? ? d : x

p or_default(nil, 1)
p or_default([], [0])
p or_default([3], [0])
p or_default(7, 1)
