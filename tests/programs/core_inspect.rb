# Array#inspect の置き換えが、p・puts・式展開・ほかの組み込みの inspect から呼ばれる（docs/decisions/2026-12-27-core-reopen-forms.md）

class Array
  def inspect = "A(#{map(&:inspect).join(" ")})"
end

class Own
  def initialize = @x = 1
  def inspect = "own#{[1]}"
end
p [1, "a\n", :b, nil, 2.5, true, 1..3, "x".."y", (1..), 2r, 1i]
p({ "a" => [1], b: 2, "c d": [], 1 => nil, nil => [[]], :+ => 1, a?: 3, :b= => 4 })

p Own.new, [Own.new], { k: Own.new }
puts "#{[1, [2]]} #{{ a: [1] }} #{Own.new.inspect}"
puts [1, [2, [nil, "s"]]], { a: [3] }
puts [[1, { a: 1 }]].join("-")
x = p([5])
p x, 1
p(p, [])
puts [1].to_s + { a: [2] }.to_s + 3.to_s + nil.to_s
puts String([4])
print [1], "a", nil, "\n"
p "lit"
puts nil.inspect, [nil].inspect, :a.inspect

S = Struct.new(:a, :b)
p S.new([1], {})
