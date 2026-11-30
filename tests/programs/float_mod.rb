# 段階9: Float#%（CRuby の flodivmod。結果の符号は右辺に従う）。docs/decisions/2026-11-30-float-mod-round.md
puts 5.5 % 2.0
puts -5.5 % 2.0
puts 5.5 % -2.0
puts -5.5 % -2.0
puts -6.0 % 2.0
puts 6.0 % -2.0
puts -0.0 % 2.0
puts 0.0 % -2.0
puts 7 % 2.5
puts -7 % 2.5
puts 7.5 % 2
puts -7.5 % -2
puts 0.1 % 0.01
puts 1.0e300 % 3.0
puts -1.0e-300 % 3.0
puts (1.0 / 0.0) % 2.0
puts 2.0 % (1.0 / 0.0)
puts -2.0 % (1.0 / 0.0)
puts 2.0 % (-1.0 / 0.0)
puts (0.0 / 0.0) % 2.0
puts 2.0 % (0.0 / 0.0)
puts 0.0 % (0.0 / 0.0)
puts 9007199254740993 % 2.0
x = 10.25
puts x % 0.5
puts "m=#{x % -3}"
