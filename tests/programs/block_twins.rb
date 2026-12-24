# 意味論にあるほかの呼び出しの組み合わせに読む、ブロックつきのメソッド: minmax・max(n)・min(n)・Hash#delete・index(v)・sort_by.with_index など
a = [3, 1, 2]
p a.minmax { |x, y| y <=> x }, (1..4).minmax { |x, y| y <=> x }, [].minmax { |x, y| x <=> y }
p a.max(2) { |x, y| y <=> x }, a.min(2) { |x, y| y <=> x }, a.max(0) { |x, y| x <=> y }, (1..5).max(9) { |x, y| x % 7 <=> y % 7 }
h = { 1 => nil, 2 => 5 }
p h.delete(1) { |k| k + 1 }, h.delete(9) { |k| k + 1 }, h.delete(2) { 7 }, h
p a.index(2) { true }, a.index(7) { true }
w = %w[bbb a cc]
p w.sort_by.with_index { |x, i| [-x.size, i] }, w.sort_by.with_index(1) { |x, i| i }, w.sort_by.each_with_index { |x, i| -i }
p w.group_by.with_index { |x, i| i.odd? }, w.take_while.with_index { |x, i| i < 2 }, w.drop_while.with_index { |x, i| i < 2 }
p w.find.with_index { |x, i| i == 1 }, w.find_index.with_index(5) { |x, i| i == 7 }, w.partition.with_index { |x, i| i > 0 }
p w.min_by.with_index { |x, i| (i - 1) * (i - 1) }, w.max_by.with_index { |x| x.size }
p [[1, 2], [3, 4]].group_by.with_index { |(a, b), i| a + b + i }
fs = []
p w.take_while.with_index { |x, i| fs << proc { [x, i] }; i < 1 }, fs.map(&:call)

def f(v) = v.take_while.with_index { |x, i| return x if i == 1; true }
p f(w)
begin
  h.freeze.delete(8) { 1 }
rescue => e
  p e.class
end
def g(h) = [1].each { |z| h.delete(8) { |k| return k + z } }
p g({}), {}.delete(3) { |k| break k * 2 }, {}.delete([1, 2]) { |k| next k if k; 1 }
def m(v, n, f) = v.max(n, &f)
def d(v, k, f) = v.delete(k, &f)
def mm(v, f) = v.minmax(&f)
r = proc { |x, y| y <=> x }
p m([1, 5, 3], 2, r), m(1..4, 2, r), mm([1, 5, 3], r), mm(1..3, r), d({ 1 => 2 }, 4, proc { |x| x + 1 }), m([1, 5], 1, nil)
begin
  d({}.freeze, 1, r)
rescue => e
  p e.class
end
