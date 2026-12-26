# 自作の `size`（attr_accessor）の値は Integer とは限らない。同じファイルに Bignum に増える変数があっても、Float の計算のまま
class Box
  attr_accessor :size
end

b = Box.new
b.size = 1.5
x = b.size
x *= 2 while x < 5
p x * 2
i = 1
i *= 4 while i < 2**70
p i
