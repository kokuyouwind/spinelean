# 名前を見せる `Object.new`（docs/decisions/2026-12-24-module-body.md）
NONE = Object.new

def pick(h, k, default = NONE)
  v = h.fetch(k, default)
  v.equal?(NONE) ? "none" : v
end

p pick({ a: 1 }, :a), pick({ a: 1 }, :b), pick({ a: 1 }, :b, nil)

o = Object.new
p o.class, [o.class, 1]
puts o.class, "a #{o.class.name}"
begin
  1 + o
rescue TypeError => e
  p e.message
end
p o == o, o == Object.new, o.equal?(NONE), Object === o, o.is_a?(Object), o.nil?
case o
when Integer then puts "integer"
when Object then puts "object"
end
h = { o => 1 }
p h[o], h[NONE], [o].include?(o), [o, NONE, o].uniq.size
