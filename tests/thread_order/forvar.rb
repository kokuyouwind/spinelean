ts = []
for i in 0..2
  ts << Thread.new { i }
end
p ts.map(&:value)
