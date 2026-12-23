# Set の freeze と frozen?（docs/decisions/2026-12-23-set-hash-rest.md）
def t; p yield; rescue => e; puts "#{e.class}: #{e.message}"; end
s = Set[1, 2]
p s.frozen?, s.freeze.equal?(s), s.frozen?, s
t { s << 3 }
t { s << 1 }
t { s.add?(1) }
t { s.delete(9) }
t { s.clear }
t { s.merge(5) }
t { s.subtract([]) }
t { s.replace(s) }
t { s.reset }
t { s.compare_by_identity }
t { s.map! { |x| puts "block"; x } }
t { s.select! { |x| puts "block"; true } }
t { s.delete_if { |x| puts "block"; false } }
p s.include?(1), s.size, s.map { |x| x + 1 }, s.each { |x| puts x }, s | [3], (s | [3]).frozen?, s.to_set.frozen?, s == Set[2, 1]
d = s.dup
d << 3
p d, d.frozen?, {s => 1}[Set[2, 1]]
n = Set[Set[1]].freeze
t { n.flatten! }
i = Set[[1]].compare_by_identity.freeze
t { i << 2 }
p i.compare_by_identity.equal?(i), i.include?([1]), i.first
u = Set[1, 2]
u.each { |x| u.freeze }
t { u << 1 }
WORDS = Set["a", "b"].freeze
p WORDS.include?("a" + ""), WORDS.frozen?
