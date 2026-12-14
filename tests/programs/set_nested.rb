# Set を要素や Hash のキーにする形と、Set の残りのメソッド（docs/decisions/2026-12-14-set-rest.md）
x = Set[1, 2, 3]
p x.include?(Set[2, 4])
p x === Set[2, 4]
p x.delete(Set[2, 4])
p x.delete?(Set[2, 4])
p x << Set[2, 4]
p x.add?(Set[4, 2])
p x.include?(Set[4, 2])
p x.delete?(Set[2, 4])
p x
y = Set[Set[1, 2], Set[2, 1], Set[3]]
p y, y.size
h = {}
h[Set[1, 2]] = 1
h[Set[2, 1]] = 2
h[Set[3]] = 3
p h
p h[Set[3]]
p h.key?(Set[1])
p h.fetch(Set[9], 0)
p h.delete(Set[1, 2])
p h
p Set[1, 2, 3].grep(Set[2, 4])
p Set[1, 2, 3].grep_v(Set[2, 4])
p Set[1, 2, 3].grep([1])
p Set[3, 1, 2, 4].divide { |v| v % 2 }
p Set[1, Set[2, 3]].flatten
p Set[1, 2].flatten!
z = Set[1, Set[2, 3]]
p z.flatten!
p z
p Set[1].merge([2], Set[3])
p Set[1].merge([2], [3], [4], 5..6)
p Set[3, 1, 2].min { |a, b| b <=> a }
p Set[3, 1, 2].max { |a, b| b <=> a }
p Set[3, 1, 2].min { |v| v }
p Set[3, 1, 2].min(2) { |a, b| b <=> a }
p Set[3, 1, 2].max(2) { |a, b| b <=> a }
p Set[3, 1, 2].max(0) { |a, b| a <=> b }
p Set[].min { |a, b| a <=> b }
