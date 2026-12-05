(1..10).each_slice(3) { |s| p s }
puts (1..5).map { |x| x * x }.sum
puts [1, 2, 3].each_with_object([]) { |x, acc| acc << x * 2 }.inspect
