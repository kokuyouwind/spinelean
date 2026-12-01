# 段階34: Array の <<・first・last・empty?・include?・reverse・join。docs/decisions/2026-12-01-common-builtins.md
def collect(n)
  xs = []
  i = 0
  while i < n
    xs << i * i
    i += 1
  end
  xs
end

xs = collect(5)
p xs
puts xs.first
puts xs.last
p [].first
p [].last
puts xs.empty?
puts [].empty?
puts xs.include?(9)
puts xs.include?(10)
puts xs.include?(nil)
puts [1, "a", nil].include?("a")
puts [1, nil].include?(nil)
ys = xs.reverse
p ys
p xs
puts xs.join(", ")
puts xs.join
puts ["a", "b", "c"].join("-")
p [1, nil, "x", true, false, 2.5, 1..3].join("|")
p [].join(",")
zs = []
zs << 1 << 2
p zs
w = (zs << 3)
w.push(4)
p zs
r = [1].reverse
r << 2
p r
q = [7]
q.pop
p q.first
p q.last
p q.empty?
