# Array の min・max のブロックの break で CRuby と Spinel が違う形（意味論は CRuby に合わせる）
# spinel-bug: reports/2026-12-13-array-minmax-block-break.md
# CRuby は break の値を返し、Spinel は break を無視して最小・最大を返す（docs/decisions/2026-12-13-range-minmax-n.md）
p([1, 2, 3].min { |a, b| break 9 })
p([1, 2, 3].max { |a, b| break a * 10 })
