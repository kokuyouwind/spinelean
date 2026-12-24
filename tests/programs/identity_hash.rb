# キーを同一性で比べる Hash（docs/decisions/2026-12-24-value-ops.md）
Point = Struct.new(:x)
a = Point.new(1)
b = Point.new(1)
seen = {}.compare_by_identity
seen[a] = 1
seen[b] = 2
seen[a] += 5
seen[:k] = 3
p seen.size, seen[a], seen[b], seen[Point.new(1)]
p seen.key?(b), seen.key?(Point.new(1)), seen.keys, seen.values
seen.each { |k, v| p [k, v] }
p seen.delete(a), seen.delete(a), seen.size, seen.compare_by_identity?
groups = {}.compare_by_identity
[a, b, a].each { |x| (groups[x] ||= []) << x.x }
p groups.size, groups[a], groups[b]
