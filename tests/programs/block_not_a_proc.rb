# Proc にできない値を & で渡したときの TypeError（docs/decisions/2026-12-25-block-passing.md）
class Plain; end
def held(&b) = b ? b.call(1) : :none
[7, 2.5, "s", [1], 1..2, Plain.new, true, nil, :succ].each do |k|
  p held(&k)
rescue TypeError => e
  p e.message
end
p(([5, 6].rindex(6, &Plain.new) rescue $!.message))
