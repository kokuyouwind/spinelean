r = catch(:done) do
  throw :done, 5
end
puts r
