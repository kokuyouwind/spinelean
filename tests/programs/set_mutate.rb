# Set を書き換えるメソッド（docs/decisions/2026-12-14-set.md）
s = Set[1, 2, 3, 4]
p s.merge([5, 6])
p s.subtract([1, 2])
p s.delete_if { |v| v > 5 }
p s.keep_if { |v| v > 3 }
p s.select! { |v| v > 3 }
p s.select! { |v| v > 4 }
p s.reject! { |v| v > 100 }
p s.reject! { |v| v > 5 }
p s.map! { |v| v * 2 }
p s.collect! { |v| v + 1 }
p s.replace([7, 8])
p s.reset
p s.classify { |v| v % 2 }
p s.filter! { |v| v > 100 }
p s
u = Set[1]
u.merge(Set[2, 3])
p u
p u.merge(1..2)
u.add(4)
p u.compare_by_identity?
p u.join
p u.join("-")
