# 組み込みのクラスに足したクラスのメソッドと、定義の間に動く呼び出しの仕様（docs/decisions/2026-12-24-core-class-stages.md）
class Array
  def self.wrap(x) = x.nil? ? [] : x.is_a?(Array) ? x : [x]
end

class Object
  def label = "value"
end

n = 5
xs = Array.wrap(n)
puts n.label

class Array
  def label = "list"
end

puts n.label, xs.label
p Array.wrap(nil)
p Array.wrap(xs)
