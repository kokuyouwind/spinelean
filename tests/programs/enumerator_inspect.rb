# Enumerator の inspect（docs/decisions/2026-12-17-rationalize-eps.md）
p [1, 2, 3].each
p [1, 2, 3].map
p [1, 2, 3].collect
p [1, 2, 3].select
p [1, 2, 3].filter
p [1, 2, 3].find_all
p [1, 2, 3].reject
p [1, 2, 3].each_with_index
p [1, 2, 3].each_slice(2)
p [1, 2, 3].each_cons(2)
p [1, 2, 3].reverse_each
p [1, 2, 3].combination(2)
p [1, 2].repeated_combination(2)
p [1, 2].repeated_permutation(2)
p (1..3).each
p (1..4).each_slice(2)
p({ a: 1, b: 2 }.each)
p 3.times
p 1.upto(3)
p 3.downto(1)
p "ab".each_char
p [[1, 2], [3]].each
p [1, 2].each.inspect
p [[1, 2].each]
e = ["x", :y, nil].each_with_index
p e
p e.to_a
