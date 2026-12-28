# spinel-bug: reports/2026-12-28-each-slice-shared-array.md
# 必須の引数のないブロックに、CRuby の each_slice・each_cons は渡す配列を使い回す。Spinel は毎回新しい配列を渡す
p [1, 2, 3].each_cons(2).map { |x = 0| x }
a = []
[1, 2, 3].each_slice(2) { |x = 1| a << x }
p a
b = []
[1, 2, 3, 4].each_slice(2) { |x = 1| b << x }
p b
p [1, 2, 3].each_slice(2).map { |x| x }
