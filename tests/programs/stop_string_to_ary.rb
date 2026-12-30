# String にも to_ary を定義したファイルの `a, b = v`。文字列も to_ary で分け、nil が返れば値のまま
class String
  def to_ary = empty? ? nil : [self, 1]
end

class Pair
  def initialize(n) = @n = n
  def to_ary = @n && [@n, :p]
end

a, b = +"ab"
p [a, b]
a, b = +""
p [a, b]
(a, b), c = "u".upcase, "w"
p [a, b, c]
a, (b, *c) = 1, :k.to_s
p [a, b, c]
a, b = Pair.new(4)
p [a, b]
a, b = ["zz", 3]
p [a, b]
a, b = nil
p [a, b]
puts "done"
