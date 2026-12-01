# 段階14: トップレベルで `&blk` を受け取るメソッドに書いたブロックの return は、プログラムを終える（CRuby と Spinel で同じ）
def m(&b)
  b.call(1)
  puts "m-after"
end
puts "a"
m { |x| return if x > 0; puts "not reached" }
puts "b"
