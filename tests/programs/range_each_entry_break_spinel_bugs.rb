# Integer の Range の each_entry の値で CRuby と Spinel が違う形（意味論は CRuby に合わせる）
# spinel-bug: reports/2026-12-13-range-each-entry-break-value.md
# break のあるブロックで break しなかったとき、CRuby は受け手を返し、Spinel は引数の位置では要素の配列を返す
# （docs/decisions/2026-12-13-range-minmax-n.md）
p((1..3).each_entry { |v| break v * 10 if v > 5 })
