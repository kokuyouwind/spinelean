begin
  raise "x"
rescue => e
  puts e.message
ensure
  puts "e"
end
