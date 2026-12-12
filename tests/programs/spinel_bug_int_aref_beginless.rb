# spinel-bug: reports/2026-12-12-int-aref-beginless-range.md
# 始まりのない Range の Integer#[] は、取り出す桁がどれも 0 なら 0（CRuby の int_aref1）。Spinel はいつも ArgumentError にする
n = 56
p n[..2]
p n[...3]
p n[..-1]
