# String#to_i（10進、段階2）。0d の接頭辞と int64 を超える値は別のファイル
puts "42".to_i
puts "-42".to_i
puts "+7".to_i
puts "  12abc".to_i
puts " \t\n\v\f\r8".to_i
puts "abc".to_i
puts "".to_i
puts "1_000".to_i
puts "1__0".to_i
puts "1_".to_i
puts "_1".to_i
puts "+_1".to_i
puts "+-1".to_i
puts "- 5".to_i
puts "0x1A".to_i
puts "0b11".to_i
puts "0o12".to_i
puts "012".to_i
puts "0_1".to_i
puts "1e3".to_i
puts "9223372036854775807".to_i
puts "-9223372036854775808".to_i
puts "00000000000000000000000000001".to_i
puts 123.to_s.to_i + 1
