# Method の値の `==` は、受け手が同じオブジェクトかで決まる（docs/decisions/2026-12-27-object-identity.md）
s = "abc"
t = "xyz".upcase
p s.method(:upcase) == s.method(:upcase), s.method(:upcase) == s.method(:downcase)
p t.method(:size) == t.method(:size), t.method(:size) == "xyz".upcase.method(:size)
a = [1, 2]
p a.method(:size) == a.method(:size), a.method(:size) == [1, 2].method(:size)
