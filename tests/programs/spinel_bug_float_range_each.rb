# spinel-bug: reports/2026-12-05-float-range-blockless-each.md
# 始まりが Float の Range の、ブロックなしの each は Enumerator を返し、回し始めるまで TypeError にならない（CRuby）。
# Spinel は each を呼んだところで TypeError「can't iterate from Float」を起こす。
e = (1.0..2.0).each
p 1
begin
  (1.0..2.0).each_slice(0) { |x| p x }
rescue ArgumentError => ex
  puts "ArgumentError: #{ex.message}"
rescue TypeError => ex
  puts "TypeError: #{ex.message}"
end
