# spinel-bug: reports/2026-12-24-array-compare-object.md
# 配列の `<=>` の要素が文字列とオブジェクトのとき、CRuby はオブジェクトの `<=>` を呼ぶ
class Object
  def <=>(other) = 3
end

class Below
  def <=>(other) = -2
end

p "a" <=> Below.new
p [1, "a"] <=> [1, Below.new]
