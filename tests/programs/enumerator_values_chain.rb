# spinel-refuses: ブロックなしの map・each の Enumerator を受け手にした呼び出し（.map.with_index・.each.to_a など）を Spinel が断る
# 値を2つ渡す Enumerator を受け手にした Enumerator（each・map・with_index など）が、値をどう渡すか
# （docs/decisions/2026-12-08-enumerator-values.md）。each・map は元の2つの値をそのまま渡す
w = [5, 6].each_with_object([])
p(w.map { |x, m| m })
p([5, 6].each.with_index.map { |x| x })
p([5, 6].each_with_index.each_with_index.map { |x| x })
p([5, 6].each_with_index.map.with_index { |x, j| [x, j] })
p([5, 6].each_with_index.each.to_a)
p([5, 6].each_with_index.each.map { |x| x })
p([5, 6].each_with_index.each.select { |x| true })
p([5, 6].each_with_index.map.to_a)
p([5, 6].each_with_index.each.next)
p([5, 6].map.with_index.map { |x| x })
p([5, 6].each_slice(1).map { |x| x })
p({a: 1}.each_with_index.map { |x| x })
p({a: 1}.each.map { |x| x })
p((1..3).each_with_index.map { |x| x })
p(3.times.each_with_index.count { |x| x > 0 })
