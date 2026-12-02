# 捕まえない raise はプログラムを例外で終える（段階39）
def f(x)
  raise ArgumentError, "bad #{x}" if x > 1
  x
end

puts f(1)
begin
  puts f(1)
ensure
  puts "ensure"
end
puts f(2)
puts "not reached"
