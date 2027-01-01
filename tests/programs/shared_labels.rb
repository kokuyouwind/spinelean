# 同じ String を2つの名前で持つ（docs/decisions/2027-01-01-string-sharing.md）
def head_of(s) = s.partition("-")[0]

def stamp(s)
  raise ArgumentError, s
rescue ArgumentError => e
  e.message
end

a = +"ab-cd"
b = a
h = head_of(a)
h << "!"
b << "?"
p h, a, a.equal?(b), stamp(a)
