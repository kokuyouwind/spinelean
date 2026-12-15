# Enumerator::Lazy の段の並びを、その場で回す形（docs/decisions/2026-12-15-enumerator-lazy.md）
xs = [5, 3, 8, 1, 9, 2]
p(xs.lazy.map { |v| v * 2 }.select { |v| v > 5 }.first(2))
p(xs.lazy.to_a)
p(xs.lazy.map { |v| v + 1 }.force)
p(xs.lazy.collect { |v| v * v }.filter { |v| v.even? }.to_a)
p(xs.lazy.reject { |v| v > 4 }.to_a)
p(xs.lazy.filter_map { |v| v * 2 if v > 3 }.first(2))
p(xs.lazy.take_while { |v| v > 2 }.to_a)
p(xs.lazy.drop_while { |v| v > 2 }.to_a)
p(xs.lazy.take(3).to_a)
p(xs.lazy.take(0).to_a)
p(xs.lazy.drop(4).to_a)
p(xs.lazy.drop(10).to_a)
p([[1, 2], 3, [4]].lazy.flat_map { |v| v }.to_a)
p(xs.lazy.collect_concat { |v| [v, -v] }.first(3))
p([1, nil, 2, nil].lazy.compact.to_a)
# 要素を1つずつ全部の段に通す（ブロックを呼ぶ順）
r = (1..6).lazy.map { |v| puts "map #{v}"; v * 3 }.select { |v| puts "sel #{v}"; v.even? }.first(2)
p(r)
p((1..3).lazy.map { |v| puts "m#{v}"; v }.take(0).to_a)
p((1..10).lazy.map { |v| puts "t#{v}"; v }.take(2).to_a)
p([1, 2, 3, 4].lazy.take_while { |v| puts "w#{v}"; v < 3 }.to_a)
# 終わりのない Range
p((1..).lazy.map { |v| v * v }.select(&:even?).first(3))
# Hash・Enumerator の元
h = { a: 1, b: 2, c: 3 }
p(h.lazy.map { |k, v| [v, k] }.to_a)
p(h.lazy.select { |k, v| v > 1 }.to_a)
p(h.lazy.to_a)
p(xs.each.lazy.map { |v| v - 1 }.to_a)
p(xs.each_slice(2).lazy.map { |a| a.sum }.to_a)
# その場で回すメソッド
p(xs.lazy.map { |v| v * 2 }.include?(16))
p(xs.lazy.map { |v| v * 2 }.count)
p(xs.lazy.select(&:odd?).sum)
p(xs.lazy.map { |v| -v }.sort)
p(xs.lazy.map { |v| v % 4 }.inject { |a, b| a + b })
p(xs.lazy.map { |v| v * 2 }.min)
p(xs.lazy.map { |v| v * 2 }.max_by { |v| -v })
p(xs.lazy.select { |v| v > 100 }.first)
# 外のローカル変数を Proc がとらえる
k = 2
p(xs.lazy.map { |v| v * k }.first(3))
total = 0
p(xs.lazy.map { |v| total += v; v }.first(2))
p(total)
