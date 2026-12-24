# 組み込みのクラスの `==` を定義し直すと、`!=` と、数の右辺に書いた値との比較も変わる（docs/decisions/2026-12-24-implicit-conversions.md）
class Integer
  def ==(o) = o.is_a?(Integer) && (self - o) % 12 < 1
end

class NilClass
  def ==(o) = o.is_a?(Integer)
end

class Symbol
  def ==(o) = false
end

def same_hour(a, b) = a == b

p(same_hour(1, 13))
p(same_hour(1, 14))
p(same_hour(-11, 1))
p(1 != 13)
p(1 != 2)
p(nil == 3)
p(nil != 3)
p(2.5 == :a)
p(2.5 == 2.5)
p(:a == :a)
p(:a != :a)
p(true == 1)
puts same_hour(3, 15) ? "same" : "other"
