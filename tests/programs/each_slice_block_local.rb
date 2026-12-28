# each_slice・each_cons のブロックだけの変数は、外の同じ名前の変数を変えない
z = 100
[1, 2].each_slice(2) { |x = 0; z| z = x }
p z
[1, 2, 3].each_cons(2) { |x = 0; z| z = x }
p z
