# ブロックなしの min_by(n)・max_by(n) の Enumerator を回す形で CRuby と Spinel が違う形（意味論は CRuby に合わせる）
# spinel-bug: reports/2026-12-15-min-by-count-enumerator.md
# CRuby（rb_nmin_run）は n が 0 なら要素を回さず、負なら ArgumentError にする。Spinel の Enumerator は n を見ずに全部の要素を回す
xs = [5, 3, 8]
p(xs.min_by(0).to_a)
begin
  p(xs.max_by(-2).to_a)
rescue ArgumentError => e
  puts e.message
end
