# 組み込みのクラスの `<=>` を定義し直す形と、文字列・配列の `<=>` が相手の `<=>` を呼ぶ形（docs/decisions/2026-12-24-implicit-conversions-2.md）
class Object
  def <=>(other) = other.is_a?(String) ? 5 : 3
end

class Symbol
  def <=>(other) = :symbol
end

class Plain
end

class Below
  def <=>(other) = -2
end

def order(a, b) = a <=> b

p "a" <=> Plain.new, "a" <=> Below.new, "a" <=> "b"
p Plain.new <=> 1, Plain.new <=> "s"
p :a <=> :b, order(:a, 1), order("b", "a"), order(1, 2)
p [1, 4] <=> [1, Below.new], [1] <=> [1, 2], [1] <=> 3
p 1 <=> Plain.new
x = [nil, 3][0]
p x&.<=>(1)
