# 数が 0 の Array#fill で CRuby と Spinel が違う形（意味論は CRuby に合わせる）
# spinel-bug: reports/2026-12-13-array-fill-empty-grow.md
# CRuby（rb_ary_fill）は数が 0 でも、始まりが長さより後ろなら始まりまで nil で伸ばす。Spinel は伸ばさない
# （docs/decisions/2026-12-13-array-rest.md）
x = [1]
p(x.fill(5, 3, 0))
p([4].fill(4, 6..4))
p([1].fill(3, 0) { |i| i })
