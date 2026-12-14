# 値を2つ渡す Enumerator の each_entry で CRuby と Spinel が違う形（意味論は CRuby に合わせる。docs/decisions/2026-12-14-builtin-enum-rest.md）
# spinel-bug: reports/2026-12-14-ewi-enumerator-each-entry.md
w = [7, 8].each_with_index
w.each_entry { |v| p v }
