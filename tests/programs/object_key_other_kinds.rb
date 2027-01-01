# 例外・Proc・Time・`x.hash` の値などのキー（docs/decisions/2027-01-01-object-show-order-keys.md）
pr = proc { 1 }
h = { 1 => 2 }
h[pr] = 3
p h[pr], h.key?(pr), h.size, h[1], h.delete(pr), h
p h[StandardError.new("a")], h.fetch(pr, 9), h.key?(Time.at(0)), h.delete(Mutex.new)
seen = { "a".hash => 1, [1, 2].hash => 2 }
p seen["a".hash], seen[[1, 2].hash], seen["b".hash], seen.size
p "a".b.hash == "a".hash
p (1..10).step(3).hash == (1..10).step(3).hash
m = {}
["x", :y, [1]].each { |v| m[v.hash] ||= v }
["x", :y, [1], 2].each { |v| m[v.hash] ||= v }
p m.values
