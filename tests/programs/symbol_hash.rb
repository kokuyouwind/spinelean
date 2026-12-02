# 段階38: Symbol をキーにした Hash（`{a: 1}`・`h[:a]`・`fetch`・`key?`・each・表示）
h = {apple: 3, banana: 5}
p h
puts h[:apple]
p h[:cherry]
h[:cherry] = 7
puts h.size
p h.key?(:banana)
p h.key?(:durian)
puts h.fetch(:apple)
puts h.fetch(:durian, 0)
p h.keys
p h.values
total = 0
h.each do |k, v|
  puts "#{k}=#{v}"
  total += v
end
puts total
m = {1 => :one, "two" => :two, three: 3, :four? => 4, :set= => 5}
p m
puts m
puts m.inspect
counts = Hash.new(0)
[:a, :b, :a, :c, :a].each { |x| counts[x] += 1 }
p counts
puts h.fetch(:durian)
