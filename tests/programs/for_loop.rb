# `for x in c ... end`（docs/decisions/2026-12-07-safe-nav-for.md）: c.each と同じ順に回す。for は新しいスコープを作らないので、
# 変数 x と本体で代入した変数はループの後も見える（一度も回らなければ nil）。値は c。仕様の証明は lean/SpinelSem/Specs/ForLoop.lean
def range_sum_for(a, b)
  s = 0
  for i in a..b
    s += i
  end
  s
end

p range_sum_for(1, 100)
p range_sum_for(3, 2)

for x in [10, 20, 30]
  last = x
  next if x == 20
  puts x
end
p x
p last

for a, b in [[1, 2], [3, 4]]
  puts a + b
end
p [a, b]

h = { "k" => 1, "m" => 2 }
for k, v in h
  puts "#{k}=#{v}"
end

r = for y in [1, 2, 3]
  break y * 100 if y == 2
end
p r
e = []
p(for z in e do end)
p z
q = for w in [5, 6] do end
p q
for t in 1..3
  for u in 1..t
    print u
  end
end
puts
p [t, u]
