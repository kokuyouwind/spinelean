# Hash の === のパターン・count(obj)・transform_keys(!) の Hash 引数・ブロックつき to_h・cycle・配列のキーの sort_by
# （docs/decisions/2026-12-15-hash-rest.md）
x = { a: 1, b: 2 }
p(x.any?({ c: 3 }))
p(x.all?({ a: 1, b: 2 }))
p(x.none?([:a, 1]))
p(x === { a: 1, b: 2 })
p(x === [1])
p(x.count({ c: 3 }))
p(x.count([:a, 1]))
p({ a: [1], b: 2 }.count([:a, [1]]))
p({ a: 1, b: 1 }.count([:b, 1]))
p(x.slice_before({ c: 3 }).to_a)
p(x.slice_after([:a, 1]).to_a)

h = { a: 1, b: 2, c: 3 }
p(h.transform_keys!({ a: :b, b: :a }) { |k| k.to_s })
h = { a: 1, b: 2, c: 3 }
p(h.transform_keys!({ a: :b, b: :a }))
h = { a: 1, b: 2 }
p(h.transform_keys!({ a: :b }) { |k| :a })
h = { a: 1, b: 2 }
p(h.transform_keys!({ c: 3 }))
p(h)
p({ a: 1, b: 2 }.transform_keys({ a: :b }) { |k| :a })
p({ a: 1, b: 2 }.transform_keys({ a: "x" }) { |k| k.to_s * 2 })

p(x.to_h { |k, v| [v, k] })
p(x.to_h { |v| [v, v] })
p(x.to_h { |k, v| [0, v] })
p(x.cycle(2).to_a)
p(x.cycle.first(3))
x.cycle(2) { |k, v| p([k, v]) }
p(x.cycle(0) { |k, v| p(k) })
p({}.cycle { |k, v| p(k) })
n = 0
x.cycle do |k, v|
  n += v
  break if n > 7
end
p(n)

p(x.sort_by { |v| v })
p(x.sort_by { |k, v| [-v, k] })
p({ b: 1, a: 1 }.sort_by { |k, v| [v, k] })
p([[2, 1], [1, 5], [1, 2]].sort_by { |v| v })
