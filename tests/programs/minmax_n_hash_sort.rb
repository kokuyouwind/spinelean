# min(n)・max(n)（Hash・Struct・Enumerator）と、組・配列の配列のブロックなしの sort・min・max
h = { 3 => "c", 1 => "a", 2 => "b" }
p h.sort
p h.min
p h.max
p h.min(2)
p h.max(2)
p h.min(0)
p h.max(5)
p({ "b" => 1, "a" => 2 }.sort)

rows = [[2, 1], [1, 5], [1, 2], [3]]
p rows.sort
p rows.min
p rows.max
p rows.min(2)
p rows.max(2)

S = Struct.new(:a, :b, :c)
s = S.new(5, 1, 3)
p s.min(2)
p s.max(2)

e = [4, 9, 2, 7].each_with_index
p e.min(2)
p e.max(1)
p [4, 9, 2, 7].each_slice(2).min(1)
p (1..6).each_cons(2).max(2)
