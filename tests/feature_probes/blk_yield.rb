def f
  yield 2
end
puts f { |x| x * 3 }
