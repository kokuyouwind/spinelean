# 段階125: Integer の Range の size（docs/decisions/2026-12-07-int-range-size.md）。
# CRuby の range_size は端がどちらも Integer なら要素の数（count と同じ）。空なら 0
p (1..10).size
p (1...10).size
p (5..1).size
p (5...5).size
p (-3..3).size
p (0..0).size
p (0...0).size
a = 3
b = 1099511627776
p (a..b).size
p (a...b).size
p (-b..a).size
r = (a..a + 4)
p r.size, r.count, r.size == r.to_a.size
# Range の Enumerator の size も同じ数から数える
p (1..10).each.size
p (1..10).map.size
p (1..10).each_slice(3).size
p (1..10).each_cons(3).size
p (1...4).each_cons(5).size
p (1..10).reverse_each.size
p (3..1).each_slice(2).size
