# 書き換えできる String を、ブロックつきの gsub! で書き換えて返す（docs/decisions/2026-12-22-string-block-more.md）
# 仕様は lean/SpinelSem/Specs/StringMask.lean

# s の中の t をみな r に書き換えて、s を返す。t がなくても（gsub! が nil でも）s を返す
def mask!(s, t, r)
  s.gsub!(t) { r }
  s
end

x = +"a-b-c"
puts mask!(x, "-", "+")
puts x
puts mask!(+"あいあ", "あ", "う")
puts mask!(+"abc", "x", "+")
puts mask!(+"abc", "", ".")
