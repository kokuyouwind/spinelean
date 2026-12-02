# 段階38: トップレベルの定数（メソッドの中からの参照、配列を指す定数の書き換え、if の枝やブロックの中の代入、Symbol の定数）
MAX = 10
NAMES = ["a", "b"]
MODE = :fast

def over?(x)
  x > MAX
end

def add_name(n)
  NAMES << n
  NAMES.size
end

p over?(5)
p over?(11)
puts add_name("c")
p NAMES
LIMIT = MAX * 2 + 1
puts LIMIT
if LIMIT > 20
  BIG = true
else
  BIG = false
end
p BIG
[1, 2].each { |x| SQ = x * x if x == 2 }
p SQ
p MODE == :fast
puts "max=#{MAX} mode=#{MODE}"
TABLE = {MAX => "ten", MODE => "fast"}
p TABLE[10]
p TABLE[:fast]

def limit_of(k)
  k == :max ? MAX : LIMIT
end

p limit_of(:max)
p limit_of(:other)
