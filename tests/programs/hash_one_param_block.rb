# 引数1つのブロックを Hash のメソッドに渡す形（docs/decisions/2026-12-12-hash-one-param-block.md）。
# each・each_pair・map・count は組の配列 [k, v] を渡し、select・reject・select! などはキーだけを渡す（CRuby の rb_yield_values）。
h = { a: 1, b: 2, c: 3 }
h.each { |pair| p pair }
h.each_pair { |pair| p pair[1] }
p(h.each { |pair| pair })
p(h.map { |pair| pair[0] })
p(h.map { |pair| pair.size })
p(h.count { |pair| pair[1] > 1 })
p(h.select { |k| k == :b })
p(h.filter { |k| k != :b })
p(h.reject { |k| k == :a })
h.each { |pair| pair[1] = 9 }
p h
p(h.each { |pair| break pair if pair[1] == 2 })
p(h.map { |pair| next 0 if pair[0] == :a; pair })
g = { 1 => 10, 2 => 20, 3 => 30 }
p(g.select! { |k| k.odd? })
p g
p(g.keep_if { |k| k > 1 })
p(g.reject! { |k| k > 5 })
p(g.delete_if { |k| k == 3 })
p g
e = {}
p(e.map { |pair| pair })
p(e.count { |pair| true })
p([5, 6].each_with_index { |x| p x })
p([5, 6].inject { |acc| acc })
s = 0
{ x: 1, y: 2 }.each { |pair| s += pair[1] }
p s
{ x: 1 }.each { |a, b, c| p [a, b, c] }
