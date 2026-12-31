# to_ary のあるファイルの、必須でない引数や *r を取るブロック（docs/decisions/2027-01-01-argument-rest-stops.md）
class W; def to_ary = [1, 2]; end
class N; def to_ary = nil; end
class Z; def initialize(a) = @a = a; def to_ary = @a; end
def d(x) = (print x; x)
vs = [0, W.new, [], [1], [1, 2], [1, 2, 3], [1, 2, 3, 4], [1, 2, 3, 4, 5], [[1, 2]], nil, Z.new([6, 7, 8])]
vs.each { |a, *b| p [a, b] }
vs.each { |a, b, *c| p [a, b, c] }
vs.each { |a, *b, c| p [a, b, c] }
vs.each { |*b, c| p [b, c] }
vs.each { |a, b = d(8)| p [a, b] }
vs.each { |a, b = d(8), c = d(b)| p [a, b, c] }
vs.each { |a, b = d(8), c = d(9), *e, f, g| p [a, b, c, e, f, g] }
vs.each { |b = d(8), *c| p [b, c] }
vs.each { |a, *, c| p [a, c] }
vs.each { |a, *| p a }
p vs.map { |a, *b| b.size }
p vs.find_index { |a, *b| b == [3] }, vs.count { |a, *b| b.empty? }, vs.rindex { |a, b = 3| b == 3 }
p vs.each { |a, *b| break b if b.size > 2 }
vs.each { |a, *b| next }
r = [1, 2, 3]
[Z.new(r)].each { |a, b = (r.clear; 5), *c| p [a, b, c] }
[Z.new(r)].each { |a, *c| c << 1; p r }
begin; [Z.new(3)].each { |a, *c| p 1 }; rescue TypeError => e; p e.message; end
