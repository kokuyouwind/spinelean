# spinel-bug: reports/2026-12-11-empty-hash-slice-key-nomethod.md
# 空の Hash リテラル {} のキーの型を、each_slice・each_cons の区切りから取ったキーへの代入でしか決められないと、
# Spinel は実行時に NoMethodError で止まる（CRuby は区切りが1つもないので何もせず {} を表示する）
h = {}
h.each_slice(2) { |s| h[s[0][0]] = 1 }
p h
g = {}
g.each_cons(1) { |s| g[s[0][1]] = s.size }
p g
