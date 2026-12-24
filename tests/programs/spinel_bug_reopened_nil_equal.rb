# spinel-bug: reports/2026-12-24-reopened-nil-equal.md
# NilClass#== を定義し直したファイルの、文字列どうしの == と、数と nil の ==（docs/decisions/2026-12-24-implicit-conversions.md）
class NilClass
  def ==(o) = o.is_a?(Float)
end

p("a" == "a")
p("a" == nil)
p(2.5 == nil)
