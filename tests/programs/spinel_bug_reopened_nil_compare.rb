# spinel-bug: reports/2026-12-24-reopened-nil-compare.md
# 開き直した Object#<=> を nil・true に呼ぶと、Spinel が作る C がコンパイルできない
class Object
  def <=>(other) = 3
end

p nil <=> 1
p true <=> "s"
