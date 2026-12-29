# 型か数の合わない引数を Array と Hash のメソッドに渡したときの例外、凍結したものを書き換えるときの例外の順、使われないブロック
# （docs/decisions/2026-12-29-array-hash-rest.md）
def tried
  p yield
rescue TypeError, ArgumentError, RangeError, IndexError, NoMethodError, FrozenError => e
  puts "#{e.class}: #{e.message}"
end

row = [3, 1, 2]
box = [nil, :a, "1", 1.9, 2, 2**63, -2**63 - 1]
box.each { |x| tried { row.first(x) } }
box.each { |x| tried { row.fetch(x) { |i| [:none, i] } } }
box.each { |x| tried { row.dup.fill(0, x) } }
tried { row.concat(3) }
tried { row.difference([1], 2) }
tried { row.zip(1) }
tried { row / 2 }
tried { row.fill(7, ("a".."b")) }
tried { row.dup.fill(7, (1..)) }
tried { {a: 1}.merge(1) }
tried { {a: 1}.fetch(:b) { |k| k.to_s } }

ice = [1, 2].freeze
tried { ice.fill("x") { 1 } }
tried { ice.fill(0, 2**62) { 1 } }
tried { ice.rotate!("x") }
tried { ice.push(1) }
tried { ice.delete(9) }
tried { ice.delete(1) }

p row.inject(10, :+) { |a, b| a * b }
p row.count(1) { false }
p row.reduce(:*)
p row.product([4, 5]) { |x| print x.sum, " " }
