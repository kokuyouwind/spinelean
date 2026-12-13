# Hash の Enumerable のメソッドの続きと、Hash が自分で定義するブロックつきのメソッド
# （docs/decisions/2026-12-13-hash-enum-methods.md）

def scores
  { alice: 3, bob: 5, carol: 4 }
end

def total_keys(h)
  n = 0
  h.each_key { |k| n += k.size }
  n
end

def doubled(h)
  h.transform_values { |v| v * 2 }
end

def bump!(h)
  h.transform_values! { |v| v + 1 }
end

def shift_keys!(h)
  h.transform_keys! { |k| k + 1 }
end

h = scores
p h.drop(1)
p h.one? { |k, v| v > 4 }
p h.grep([:bob, 5]) { |kv| kv[0] }
p h.grep_v([:bob, 5])
p h.max
p h.min
p total_keys(h)
sum = 0
h.each_value { |v| sum += v }
p sum
p doubled(h)
p h.transform_keys { |k| k.to_s }
bump!(h)
p h
g = { 1 => :a, 2 => :b, 3 => :c }
p shift_keys!(g)
h.each_entry { |kv| print kv[0], " " }
puts
