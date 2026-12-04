# spinel-bug: reports/2026-12-04-uniq-block-int-float-key.md
# uniq のブロックの値は eql? で比べる（CRuby の rb_ary_uniq は Hash のキーにする）。1 と 1.0 は eql? でない。
# Spinel はブロックの値が Integer と Float で値が等しいと同じキーとみなす（ブロックなしの uniq は正しい）。
p [2, 3].uniq { |x| x > 2 ? 1 : 1.0 }
p [1, 1.0].uniq { |x| x }
p [1, 1.0].uniq
