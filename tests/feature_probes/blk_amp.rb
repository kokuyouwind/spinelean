def f(&b)
  b.call(4)
end
puts f { |x| x + 1 }
