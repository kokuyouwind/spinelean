# 段階6（Float）: リテラル、四則演算、Integer との混ざった演算と比較、to_s の固定小数点 / 指数表記
puts 1.5
puts 0.1 + 0.2
puts 1.0 / 3
puts 7 / 2.0
puts 7.0 / 2
puts 3 * 1.5
puts 1 - 0.25
puts 2.5 - 1
puts -0.0
puts 1e15
puts 123456789012345.6
puts 1e16
puts 0.0001
puts 0.00001
puts 1.7976931348623157e308
puts 5e-324
puts 1_000.5
puts 1 == 1.0
puts 9007199254740993 == 9007199254740992.0
puts 9007199254740993 > 9007199254740992.0
puts 2 < 2.5
puts 2.5 >= 3
puts 0.0 == -0.0
puts 1.0 != 1
puts 1.0 == nil
puts "x=#{2.0 * 3}"
puts 3.to_f
puts 2.5.to_s + "!"
puts 2.7.to_i
puts -2.7.to_i
puts 2.5.round
puts -2.5.round
puts 2.7.floor
puts -2.7.floor
puts -2.2.ceil
puts 1.5.to_f
x = 0.5
i = 0
while x < 100.0
  x = x * 3
  i = i + 1
end
puts x
puts i
