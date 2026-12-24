a = [1]
t = Thread.new { a.size }
begin
  a << 1
  raise "z"
rescue => e
  p e.message
end
p t.value
