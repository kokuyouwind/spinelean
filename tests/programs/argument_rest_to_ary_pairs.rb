# to_ary のあるファイルで、2つの値を受け取るブロック（docs/decisions/2027-01-01-argument-rest-stops.md）
class N; def to_ary = nil; end
[N.new].each { |a, *b| p a.class, b }
[N.new].each { |a, b = 3| p a.class, b }
[1].each_with_index { |a, *b| p a, b }
{a: 1}.map { |a, *b| p a, b }
{a: 1}.select { |a, b = 4| p a, b }
{a: 1}.find { |a, b = 4| p a, b }
[1].product([5]) { |a, *b| p a, b }
[1].product([5]) { |a, b = 4, *c| p a, b, c }
class W; def to_ary = [1, 2]; end
[W.new, 3].each { |a = 5| p a.class }
[W.new, 3].each { |*a| p a.size }
[W.new, 3].each { |a, | p a }
x = 5
[W.new, 3].each { |a, x = 6| p x }
p x
