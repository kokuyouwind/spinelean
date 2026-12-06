# 段階124: Enumerator を受け手にした、ブロックなしの Enumerable の呼び出し（docs/decisions/2026-12-07-enumerator-chain.md）。
# ブロックなしの map・select・each_slice・each_cons・each_with_object・reverse_each は Enumerator を返し、そのまま繰り返せる
p 3.times.each_slice(2).to_a
p 5.times.each_cons(2).to_a
p 3.times.map.to_a
p 3.times.select.to_a
p 4.times.each_slice(2).map { |a| a.sum }
p 4.times.each_cons(3).size
p 5.times.each_slice(2).size
p 3.times.each_with_object([]).to_a
p 3.times.map.with_index { |x, i| x * 10 + i }
p 4.times.select.with_index { |x, i| i.even? }
xs = [1, 2, 3, 4, 5]
p xs.each.each_slice(2).to_a
p xs.each.map { |x| x * 2 }
p xs.each.each_cons(2).map { |a, b| a + b }
p xs.map.each_slice(2).to_a
p xs.each_slice(2).each_slice(2).to_a
p xs.each.filter_map { |x| x * 3 if x.odd? }
p xs.each.flat_map { |x| [x, x] }
p xs.each.each_with_object([]) { |x, acc| acc << x * x }
p (1..4).each.each_slice(3).to_a
p (1..4).map.each_cons(2).to_a
h = { a: 1, b: 2, c: 3 }
p h.each.each_slice(2).to_a
p h.each.map { |k, v| v }
p 6.times.each_slice(2).each_slice(2).size
p 2.times.reverse_each.to_a
p xs.each.reverse_each.to_a
