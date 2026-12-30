# トップレベルの define_method が読む変数の `v += 2`。変数はグローバル変数に変わる（docs/decisions/2026-12-30-core-and-conversion-stops.md）

v = 4
define_method(:dm) { |a = v| a }
p v
v += 2
p v
p dm
class Array
  def +(o) = :new
end
p [1] + [2]
