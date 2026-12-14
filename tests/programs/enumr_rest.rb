# Enumerator の compact・drop・grep・grep_v・each_entry・one? と、ブロックつきの sort（docs/decisions/2026-12-14-builtin-enum-rest.md）
e = [3, nil, 1, nil, 2].each
p e.compact
p e.drop(2)
p e.drop(0)
p e.drop(9)
p [1, 2, 3, 4].each.grep(2..3)
p [1, 2, 3, 4].each.grep_v(2..3)
p [1, 2, 3, 4].each.grep(2..3) { |v| v * 10 }
p [1, 2, 3, 4].map.grep(3)
p %w[a bb ccc].each.grep("bb") { |s| s.size }
[1, 2].each.each_entry { |v| p v }
r = [5, 6].each.each_entry { |v| v }
p r.to_a

# 値を2つ渡す Enumerator: compact・drop・grep・each_entry はまとめた配列、one? のブロックは値を分けて受ける
w = [7, 8, 9].each_with_index
p w.compact
p w.drop(1)
p w.grep([8, 1])
p w.grep_v([8, 1])
p w.one? { |x, i| i == 1 }
p w.one? { |x| x == 9 }

p [1, 2, 3].each.one? { |v| v > 2 }
p [1, 2, 3].each.one? { |v| v > 1 }
p({ a: 1, b: 2 }.each.one? { |k, v| v == 2 })
p({ a: 1, b: 2 }.each.grep([:a, 1]))
p({ a: 1 }.each.drop(0))

# drop の負の数
begin
  [1].each.drop(-1)
rescue ArgumentError => ex
  p ex.message
end

# ブロックつきの sort（Enumerator・Range・Hash）
p [3, 1, 2].each.sort { |a, b| b <=> a }
p (1..4).sort { |a, b| b <=> a }
p({ a: 2, b: 1 }.sort { |x, y| x[1] <=> y[1] })
p [[2, :x], [1, :y]].each_with_index.sort { |a, b| a[1] <=> b[1] }
