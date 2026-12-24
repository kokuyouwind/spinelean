t = Thread.new { Thread.new { puts "x" }.join; 1 }
puts "y"
p t.value
