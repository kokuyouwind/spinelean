# spinel-bug: reports/2026-12-03-uniq-block-single.md
# 要素が1つ以下の配列の uniq は、ブロックを呼ばずに写しを返す（CRuby の rb_ary_uniq）。
# Spinel は要素が1つでもブロックを呼ぶ。
x = [7].uniq { |v| puts "called"; v }
p x
y = [7, 8].uniq { |v| puts "called"; v }
p y
