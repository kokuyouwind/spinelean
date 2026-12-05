queue = [1, 2, 3]
until queue.empty?
  x = queue.shift
  puts x
  queue << x * 10 if x < 3
end
