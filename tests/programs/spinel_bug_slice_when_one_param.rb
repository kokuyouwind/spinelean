# spinel-bug: reports/2026-12-03-slice-when-one-param.md
# chunk_while・slice_when に引数が1つのブロックを渡すと、Spinel は実行時に NoMethodError（undefined method 'slice_when'）になる。
# CRuby はブロックに前の要素だけを渡す。
p [1, 2, 3].slice_when { |a| a.odd? }.to_a
p [1, 2, 3].chunk_while { |a| a.odd? }.to_a
