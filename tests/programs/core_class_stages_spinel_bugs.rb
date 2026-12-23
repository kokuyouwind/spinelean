# 後で開き直すメソッドを、その前に呼ぶ形。Spinel は後の定義を呼ぶ（docs/decisions/2026-12-24-core-class-stages.md）
# spinel-bug: reports/2026-12-24-reopen-before-definition.md
class Object
  def label = "value"
end

xs = [1]
puts xs.label

class Array
  def label = "list"
end

puts xs.label
