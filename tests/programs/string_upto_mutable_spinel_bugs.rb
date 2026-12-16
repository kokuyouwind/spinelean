# 書き換えできる String のブロックなしの upto は、回すときの中身から数える（docs/decisions/2026-12-16-struct-string-more.md）
# spinel-bug: reports/2026-12-16-string-upto-enum-snapshot.md
s = +"a"
e = s.upto("e")
p e.to_a
s << "a"
p e.to_a
