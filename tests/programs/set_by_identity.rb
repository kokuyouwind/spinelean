# 要素を同一性で比べる Set（docs/decisions/2026-12-23-set-hash-rest.md）
a = [1]
b = [1]
s = Set[a, 5, :k].compare_by_identity
p s, s.compare_by_identity?, s.include?(a), s.include?(b), s.include?(5), s === :k
s << b << a
p s, s.size, s.add?(b), s.delete?([1]), s.delete(b)
t = "x" + "y"
u = "x" + "y"
q = Set.new.compare_by_identity.merge([t, u, t])
t << "z"
p q, q.include?(t), q.size, q.dup.delete(u), q.map { |v| v.size }
# 新しい Set の比べ方: `|`・`-`・`^`・`dup` は自分と同じ、`&`・`Set.new`・`flatten` はふつうの Set
p (s | [[1]]), (s | [[1]]).compare_by_identity?, s - [[1]], s - [a], s & [[1]], (s & [a]).compare_by_identity?
p s ^ [a, 7], Set[[1]] | [a, b], Set.new(s).compare_by_identity?, s.dup.compare_by_identity?, s.flatten.compare_by_identity?
p Set[1].compare_by_identity == Set[1], Set[].compare_by_identity == Set[], s == s.dup, s <=> Set[a, 5, :k], Set[a] <=> Set[b].compare_by_identity
p s.subset?(Set[[1], 5, :k]), s.superset?(Set[[1]]), Set[[1]].intersect?(s), s.disjoint?([[1]])
v = Set[1]
v.replace(s)
p v.compare_by_identity?, v.replace([3]).compare_by_identity?, v.replace(Set[4]).compare_by_identity?
w = Set[a, b].compare_by_identity.add(b)
p w.map! { |x| x.dup }, w.compare_by_identity?, w.clear.compare_by_identity?
begin
  Set[1].each { |x| v.each { v.compare_by_identity } }
rescue RuntimeError => e
  puts e.message
end
class Node
  attr_reader :id
  def initialize(id) = @id = id
end
n = Node.new(1)
r = Set.new.compare_by_identity
r << n << Node.new(1) << n
p r.size, r.include?(n), r.map { |x| x.id }, Set[1] ^ [1, 1]
