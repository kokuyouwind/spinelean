# キーにした後で書き換えた Array（docs/decisions/2026-12-20-array-keys.md）。CRuby はキーを入れたときの hash を覚えているので、
# 書き換えた後は、いまの中身でも前の中身でも探せない（rehash するまで）。
a = [1]
h = { a => 1 }
p h[[1]]
a << 2
p h[[1]]
p h[[1, 2]]
p h
h[[1, 2]] = 5
p h.size
p h.values
