# 幅を省いたブロックつきの Range#step で CRuby と Spinel が違う形（意味論は CRuby に合わせる）
# spinel-bug: reports/2026-12-12-range-step-noarg-block.md
# CRuby は幅 1 で要素を渡し、Spinel はブロックを呼ばずに受け手を返す（docs/decisions/2026-12-12-range-methods.md）
r = (1..3).step { |v| print v }
puts
p r
