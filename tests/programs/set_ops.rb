# Set の集合演算・比べ方（docs/decisions/2026-12-14-set.md）: 結果の並びは CRuby と同じ
s = Set[3, 1, 2]
t = Set[2, 5, 3]
p s & t
p t & s
p s | t
p t | s
p s - t
p t - s
p s ^ t
p t ^ s
p s + t
p s.union(t)
p s.intersection(t)
p s.difference(t)
p s & [2, 3]
p s | [9]
p s - [1]
p s ^ [1, 9]
p s & (2..9)
p s <=> t
p s <=> Set[3, 1, 2]
p s <=> Set[1]
p s <=> Set[1, 2, 3, 4]
p s <=> 1
p s.subset?(Set[1, 2, 3, 4])
p s <= s
p s < s
p s.proper_subset?(Set[1, 2, 3, 4])
p s.superset?(Set[1])
p s >= Set[1, 9]
p s > Set[1]
p s.disjoint?(t)
p s.disjoint?(Set[8])
p s.intersect?(t)
p s.intersect?([1])
p s == Set[2, 1, 3]
p s != Set[2, 1, 3]
p s == t
p s == 1
p s.eql?(Set[3, 1, 2])
