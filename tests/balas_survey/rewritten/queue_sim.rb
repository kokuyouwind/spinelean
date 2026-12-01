queue = [1, 2, 3]
head = 0
until head == queue.length
  x = queue[head]
  head += 1
  puts x
  queue.push(x * 10) if x < 3
end
