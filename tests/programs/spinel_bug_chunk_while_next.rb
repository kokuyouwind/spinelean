# spinel-bug: reports/2026-12-03-chunk-while-next-value.md
# chunk_while・slice_when のブロックで、条件つきの `next v` の値が使われない（Spinel は後ろの式まで進むように見える）。
# 条件をつけない `next v` と、三項演算子で書いたものは CRuby と同じになる。
p [5, 4, 6, 7].chunk_while { |a, b| next false if b == 7; a < b }.to_a
p [5, 4, 6, 7].chunk_while { |a, b| next false if b == 7; true }.to_a
p [5, 4, 6, 7].slice_when { |a, b| next true if b == 7; a > b }.to_a
