# Range（段階11。docs/decisions/2026-12-01-range-until.md）: リテラル、puts と式展開、include? など、each と map、break と next
r = 1..5
puts r
puts "#{1...4} #{r}"
puts (1..5).include?(3)
puts (1..5).include?(5)
puts (1...5).include?(5)
puts (1..5) === 0
puts (1..5).member?(2)
puts (1..5).cover?(6)
puts (-3..-1).include?(-2)
puts (1..3) == (1..3)
puts (1..3) == (1...3)
puts (1..5) == 3
puts 3 == (1..5)
puts (1..5).first
puts (1...5).last
s = 0
(1..4).each { |i| s += i }
puts s
x = (3...6).each { |i| puts i }
puts x
a = (1..3).map { |i| i * i }
puts a[2]
puts a.size
(5..1).each { |i| puts i }
puts (5..1).map { |i| i }.size
lo = 2
hi = 4
w = lo..hi
puts w.include?(3)
puts w.include?(hi + 1)
c = 0
(1..10).each { |i| c += i; break if i == 4 }
puts c
v = (1..3).each { |i| break i * 10 if i == 2 }
puts v
(1..6).each do |i|
  next if i % 2 == 0
  puts i
end
