# 書き換えできる String のブロックなしの upto・each_char（Enumerator。回すときの中身を読む。
# docs/decisions/2026-12-16-struct-string-more.md）
s = +"a"
p s.upto("e").to_a
c = +"xy"
ec = c.each_char
p ec.to_a
c << "z"
p ec.to_a
p ec.size
p c.each_char.with_index.map { |ch, i| ch * (i + 1) }
p (+"hello").upto("l").to_a
