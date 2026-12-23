# lean-out-of-model: cruby
# 等しい組のある sort と、順序にならない sort（結果は CRuby では libc の qsort_r しだい。意味論は Spinel モードだけ
# Spinel の手順で並べる。docs/decisions/2026-12-22-sort-enumerator-rest.md）
xs = [3, 1, 2]
p(xs.sort { |v| v })
p(xs.sort! { |v| v })
p xs
p((1..5).sort { |v| v })
S = Struct.new(:a, :b)
p(S.new(1, 2).sort { |v| v })
p(Set[1, 2, 3].sort { |v| v })
p([1, 2, 3].each.sort { |v| v })
p(%w[pear fig apple kiwi date].sort { |a, b| a.size <=> b.size })
p([5, 3, 1, 4, 2, 9, 8].sort { |a, b| a % 2 <=> b % 2 })
p([1, 2.0, 1.0, 3, 2].sort { |a, b| a <=> b })
ys = [21, 11, 2, 1, 12]
ys.sort! { |a, b| a % 10 <=> b % 10 }
p ys
