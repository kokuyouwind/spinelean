# Set の基本（docs/decisions/2026-12-14-set.md）: 作る・入れる・消す・調べる・表示
s = Set.new([3, 1, 2, 2])
p s
puts s
puts s.size
puts s.length
p s.empty?
p Set.new.empty?
p Set.new
p Set.new(1..3)
p Set[1, 2, 3]
p [1, 1, 2].to_set
p (1..3).to_set
p Set["a", :b, nil, 1.5, true]
s << 5
s.add(1)
p s
p s.add?(1)
p s.add?(9).size
p s.delete?(100)
p s.delete?(9).size
p s.delete(5)
p s.include?(3)
p s.member?(7)
p s === 3
p s.to_a
p s.first
p s.first(2)
p s.to_set.size
puts s.inspect
puts s.to_s
puts "set: #{s}"
p s.clear
p s.empty?
t = Set[1, 2]
p t.map { |v| v + 1 }
p t.is_a?(Set)
p t.is_a?(Enumerable)
p t.count
p t.min
p t.max
p t.sum
p t.sort
p t.reduce(0) { |a, b| a + b }
p t.select { |v| v > 1 }
p t.reject { |v| v > 1 }
p t.partition { |v| v > 1 }
p t.group_by { |v| v % 2 }
p t.find { |v| v > 1 }
p t.any? { |v| v > 1 }
p t.all? { |v| v > 1 }
p t.to_a.include?(2)
p t.include?(2.0)
p t.join("-")
p t.each { |v| v }
