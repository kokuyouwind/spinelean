# ブロックつきの Array#fill の位置の引数で CRuby と Spinel が違う形（意味論は CRuby に合わせる）
# spinel-bug: reports/2026-12-13-array-fill-block-position.md
# CRuby（rb_ary_fill）は位置の nil を 0（数の nil は残り全部）として読み、前にはみ出す Range は RangeError にする。
# Spinel はブロックつきのときだけ nil で TypeError になり、前にはみ出す Range でも RangeError にならない（docs/decisions/2026-12-13-array-rest.md）
x = [1, 2, 3]
p(x.fill(1, nil) { |i| i * 10 })
begin
  p([0, 1].fill(-4...-1) { |i| i })
rescue RangeError => e
  puts e.message
end
p(x.fill(nil) { |i| i })
