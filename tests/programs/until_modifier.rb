# until と修飾子の if・unless・while・until（段階11）
n = 0
until n >= 3
  n += 1
end
puts n
n += 1 until n >= 10
puts n
puts "if" if n == 10
puts "unless" unless n == 11
puts "no" if n == 11
puts "no" unless n == 10
k = 0
k += 2 while k < 7
puts k
m = 0
until m == 5 do m += 1 end
puts m
i = 0
s = 0
until false
  i += 1
  next if i == 2
  s += i
  break if i >= 4
end
puts s
r = until true do end
puts r == nil
