# Lazy の uniq・grep・grep_v・eager と、値を2つ渡す段の compact・Proc つき with_index（docs/decisions/2026-12-15-enumerator-lazy-two.md）
# spinel-refuses: 固定した版の Spinel は Enumerator::Lazy の grep・grep_v・eager と、値を2つ渡す Lazy の compact・uniq などを受けつけない
x = [5, 6, 7].each_with_index
p(x.lazy.compact.map { |v| v }.to_a)
p(x.lazy.with_index { |v, i| p [v, i] }.map { |v| v }.to_a)
p(x.lazy.uniq { |v| v.size }.to_a)
p([5, 6, 7].lazy.grep(6..7).to_a)
p([5, 6, 7].lazy.grep(6..7) { |v| v * 2 }.to_a)
p([5, 6, 7].lazy.grep_v(6..7).to_a)
p([1, 5, 2, 6].lazy.map { |v| v * 2 }.grep(3..10).with_index(1).to_a)
e = [1, 2, 3].lazy.map { |v| v * 2 }.eager
p(e.map { |v| v + 1 })
p(e.first)
p(e.each_slice(2).to_a)
p(x.lazy.select { true }.eager.map { |v| v })
p([1, 2].each_with_index.cycle(2).to_a)
