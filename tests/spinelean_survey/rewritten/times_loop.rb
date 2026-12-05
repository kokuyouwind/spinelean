total = 0
10.times { |i| total += i }
puts total
line = ""
(1..5).each { |i| line = line + "#{i} " }
puts line
i = 5
while i >= 1
  puts i
  i -= 1
end
