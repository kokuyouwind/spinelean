n = 0
begin
  n += 1
  raise "x" if n < 3
  puts n
rescue
  retry
end
