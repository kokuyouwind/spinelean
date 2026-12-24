i = 0
ts = []
while i < 3
  ts << Thread.new { i }
  i += 1
end
p ts.map(&:value)
