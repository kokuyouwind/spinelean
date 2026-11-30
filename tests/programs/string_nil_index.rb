# 範囲外の添字は nil で、nil + String は NoMethodError
puts "abc"[1] + "z"
puts "abc"[9] + "z"
