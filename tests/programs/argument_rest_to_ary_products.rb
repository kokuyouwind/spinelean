# to_ary のある値を渡す product のブロック（docs/decisions/2027-01-01-argument-rest-stops.md）
class W; def to_ary = [7, 8]; end
a = [1, 2]
k = []
a.product(3..4) { |x, y| k << x + y } rescue k << $!.class << $!.message
a.product(W.new) { |x, y| k << x * y }
p a.product(W.new) { |x, y| break y }
p a.product(a) { |x, *y| k << y }.equal?(a), k
def g(xs, ys) = (n = 0; xs.product(ys) { |x, y| n += x * y if x < y }; n)
p g([1, 2], W.new), g([1], [2])
