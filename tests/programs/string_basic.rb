# 不変な String の基本（段階2）: リテラル、連結、長さ、添字、==、!=、Integer#to_s、式展開、puts の改行
s = "Balas" + "Ruby"
puts s
puts s.length
puts s[0]
puts s[-1]
puts s[8]
puts s[9]
puts s[-9]
puts s[-10]
puts ""[0]
puts "".length
puts s == "BalasRuby"
puts s != "BalasRuby"
puts s == "balasruby"
puts s == 1
puts 1 == s
puts 12.to_s + (-34).to_s
puts "n=#{1 + 2}, t=#{true}, f=#{false}, nil=[#{nil}], s=#{s[0]}#{s.length}"
puts "a#{"b#{1}c"}d"
puts "x" "y#{2}"
puts "tab\tquote\"hash\#{} back\\slash"
puts "nul\0byte".length
puts "ends with newline\n"
puts "two newlines\n\n"
puts "\n"
puts "a", "b\n", "c"
puts 'single #{quoted}'
