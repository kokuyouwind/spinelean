# spinel-bug: reports/2026-12-27-reopened-scalar-inspect-p.md
# `p` は、数と nil でも置き換えた inspect を呼ぶ（docs/decisions/2026-12-27-core-reopen-forms.md）
class Integer
  def inspect = "i#{self}"
end

class NilClass
  def inspect = "nope"
end

p 1, [1], nil
p 1..2
