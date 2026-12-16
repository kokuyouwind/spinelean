# Set のブロックなしの each_slice・each_cons・each_with_object・cycle・min_by(n)・max_by(n)・lazy など、Enumerator を返す形
# （docs/decisions/2026-12-16-set-enumerators.md）
x = Set[1, 2, 3, 4, 5]
p(x.each_slice(2).to_a)
p(x.each_cons(3).to_a)
p(x.each_with_object([]).to_a)
p(x.each_with_object(Set[2, 4]).to_a)
p(x.each_slice(2).map { |a| a.sum })
p(x.each_cons(2).select { |a, b| b - a == 1 }.size)
p(x.each_with_index.to_a)
p(x.select.with_index { |v, i| i.even? })
p(x.cycle(2).to_a)
p(x.cycle.first(7))
p(x.cycle(0).to_a)
p(Set[].cycle.to_a)
p(x.min_by(2).to_a)
p(x.max_by(2).to_a)
p(x.min_by.to_a)
p(x.max_by.with_index { |v, i| -i })
p(x.lazy.map { |v| v * 2 }.select { |v| v > 4 }.first(2))
p(x.lazy.to_a)
p(x.reject.with_index { |v, i| i > 1 })
p(x.each_slice(2) { |a| p a })
p(x.each_cons(4) { |a| p a })
r = []
x.cycle(2) { |v| r << v }
p(r)
