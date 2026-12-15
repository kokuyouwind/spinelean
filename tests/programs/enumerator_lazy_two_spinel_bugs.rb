# 値を2つ渡す Enumerator の lazy で CRuby と Spinel が違う形（意味論は CRuby に合わせる。docs/decisions/2026-12-15-enumerator-lazy-two.md）
# spinel-bug: reports/2026-12-15-lazy-two-values.md
# CRuby の Lazy は2つの値を配列にまとめて段のあいだを渡し、map・take_while・drop_while・count などのブロックには分けて渡す
# （`{ |v| }` の v は1つ目）。Spinel はまとめた配列のまま渡し、drop_while の2つ目を nil にする
x = [5, 6, 7].each_with_index
p(x.lazy.map { |v| v }.to_a)
p(x.lazy.select { |v, i| i > 0 }.map { |v| v }.to_a)
p(x.lazy.drop_while { |v, i| i < 1 }.map { |v, i| i }.to_a)
p(x.lazy.count { |v| v > 5 })
# Enumerator#with_object を、map の Enumerator に Spinel は NoMethodError にする（each の Enumerator は CRuby と同じ）
p([1, 2, 3].map.with_object([]) { |v, m| m << v })
