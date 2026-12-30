# spinel-bug: reports/2026-12-30-include-to-str.md
# 配列の include?・index が、to_str を持つ値の == に聞く（docs/decisions/2026-12-30-core-and-conversion-stops.md）

class Any
  def to_str = "any"
  def ==(o) = true
end
p ["b"].include?(Any.new), ["b"].index(Any.new)
