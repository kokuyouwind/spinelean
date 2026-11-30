# ZeroDivisionError の前に出した行は両方で出力される。
def half(n, d)
  n / d
end

puts half(10, 2)
puts half(1, 0)
