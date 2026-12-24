# 数と Rational・Complex を比べる == と、== で要素を探すメソッド（docs/decisions/2026-12-24-num-object-equality.md）。
# 数が Rational・Complex のどちら側にあっても、値で比べる。

half = Rational(1, 2)
one = Complex(1, 0)

p [half].count(0.5)
p [half, 1].include?(0.5)
p [0.5, 1].include?(half)
p [one, 2].count(1)
p [Complex(1, 2)].include?(1)
p [Rational(3)].index(3)
p [3, Rational(3), 4].rindex(3)

p [half] == [0.5]
p [0.5] == [half]
p [Rational(2)] == [2]
p [one] != [1]
p [[half]].include?([0.5])

p [[half, :h]].assoc(0.5)
p [[:h, one]].rassoc(1)
p [half, 2].delete(0.5)

h = { a: half, b: one }
p h.value?(0.5)
p h.key(1)
p h == { a: 0.5, b: 1 }

# 種類の違う数は eql? でないので、Hash のキーと uniq・- では別の値
p({ half => 1 }[0.5])
p [half, 0.5].uniq.size
p [half] - [0.5]
