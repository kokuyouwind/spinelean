# Integer の Range のブロックつきの max で CRuby と Spinel が違う形（意味論は CRuby に合わせる）
# spinel-bug: reports/2026-12-13-range-minmax-block-refused.md
# ブロックの値が `<=>` の値でないと Spinel はコンパイルできない（docs/decisions/2026-12-13-range-minmax-n.md）
p((1..3).max { |a, b| a - b })
