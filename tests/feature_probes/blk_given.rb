def f
  block_given? ? 1 : 0
end
puts f
puts f { }
