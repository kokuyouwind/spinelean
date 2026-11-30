# while・再代入・真偽値と nil の値（BalasRuby 段階1）
i = 0
s = 0
while i < 10
  s = s + i
  i = i + 1
end
puts s
puts(while false
end)
flag = true
while flag
  flag = false
  puts flag
end
x = nil
puts x
puts i == 10
