# Hash のブロックつき to_h の例外のメッセージで CRuby と Spinel が違う形（意味論は CRuby に合わせる）
# spinel-bug: reports/2026-12-02-enum-to-h-message.md
# CRuby の Hash#to_h { } は rb_hash_set_pair で「wrong element type C (expected array)」（nil・true・false はその名前）と
# 「element has wrong array length (expected 2, was n)」。Spinel は Array#to_h の形のメッセージ（「at 0」つき、nil は NilClass）を出す
# （束 T15 と同じ根。docs/decisions/2026-12-15-hash-rest.md）
x = { a: 1, b: 2 }
def bad_pair(i, k)
  case i
  when 0 then 1
  when 1 then nil
  when 2 then true
  when 3 then [k]
  else [k, k, k]
  end
end
5.times do |i|
  begin
    p(x.to_h { |k, v| bad_pair(i, k) })
  rescue TypeError, ArgumentError => e
    p(e.message)
  end
end

