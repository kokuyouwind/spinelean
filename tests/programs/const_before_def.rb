# 段階38: 代入する前の定数をメソッドの中から参照すると NameError（CRuby と Spinel で同じ）
def scale(x)
  x * FACTOR
end

puts 1
puts scale(2)
FACTOR = 3
