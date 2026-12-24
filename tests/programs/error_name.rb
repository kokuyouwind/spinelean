# NameError・NoMethodError の name（docs/decisions/2026-12-24-value-ops.md）
begin
  nil.upcase
rescue NoMethodError => e
  p e.name, e.message
end
def size_of(v)
  v.size
rescue NameError => e
  e.name
end
p size_of([1, 2]), size_of(nil), size_of(true)
