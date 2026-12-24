# combination・permutation・cycle などの Enumerator の size（docs/decisions/2026-12-24-binary-keys-symbols.md）
a = [3, nil, 5]
[-1, 0, 1, 2, 3, 4].each { |k|
  p [k, a.combination(k).size, a.permutation(k).size, a.repeated_combination(k).size, a.repeated_permutation(k).size]
  p [k, [].combination(k).size, [].permutation(k).size, [].repeated_combination(k).size, [].repeated_permutation(k).size]
}
p a.permutation.size, [3, nil].repeated_permutation(2).size, a.each_slice(2).size, a.map.size
p [].cycle.size, [1, 2].cycle(3).size, [1, 2].cycle(-1).size, (1..3).cycle(2).size, { a: 1 }.cycle(4).size
