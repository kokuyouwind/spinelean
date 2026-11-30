# 段階4: 外に出ないブロック（each・map・times）と、ブロックの変数の範囲
a = [1, 2, 3]
s = 0
a.each { |v| s = s + v }
puts s
x = 5
a.each { |x| s = s + x }
puts x
puts s
b = a.map { |v| v * v }
puts b[2]
puts b.size
r = a.each { |v| v }
puts r.size
n = 0
4.times { |i| n = n + i }
puts n
puts 3.times { |i| i }
(-2).times { |i| puts i }
m = 0
a.each { |v| if m < 4 then a.push(v) end; m = m + 1 }
puts m
puts a.size
k = 0
[1, 2].each { k = k + 10 }
puts k
2.times { |i| [10, 20].each { |j| puts i + j } }
