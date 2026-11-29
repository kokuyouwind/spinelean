def fib_acc(n, a, b)
  if n == 0
    a
  else
    fib_acc(n - 1, b, a + b)
  end
end

puts fib_acc(50, 0, 1)
