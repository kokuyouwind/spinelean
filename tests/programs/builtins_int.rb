# 段階34: Integer の even?・odd?・zero?・abs・chr。docs/decisions/2026-12-01-common-builtins.md
puts 4.even?
puts 3.even?
puts (-4).even?
puts (-3).odd?
puts 0.odd?
puts 0.zero?
puts (-1).zero?
puts 5.abs
puts (-5).abs
puts 0.abs
puts 9223372036854775807.abs
puts (-9223372036854775807).abs
puts 65.chr
puts 122.chr
p 32.chr
p 126.chr
p 10.chr
p 9.chr
p 7.chr
p 27.chr
puts 97.chr.ord
i = 97
s = ""
while i < 102
  s = s + i.chr
  i += 1
end
puts s
