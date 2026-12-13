# Proc の合成（<< >>）・curry・call の別名・to_proc・lambda?・arity・parameters
# （docs/decisions/2026-12-13-proc-compose-curry.md）
f = proc { |v| v + 1 }
g = proc { |v| v * 2 }
l = lambda { |v| v * 3 }
p((f << g).call(1))
p((f >> g).call(1))
p((f << l).call(2))
p((l >> f).call(2))
p((f << g >> l).call(1))
p f.to_proc.call(4)
p f[5]
p f === 5
p f.yield(5)
p [f.arity, l.arity, proc { |a, b| a }.arity, proc { }.arity, lambda { }.arity]
p [f.lambda?, l.lambda?, (f << g).lambda?, (f << l).lambda?, (l << g).lambda?, (f >> l).lambda?, (l >> f).lambda?]
p [(f << g).arity, (l >> f).arity, f.curry.arity, l.curry.arity]
p f.parameters
p l.parameters
p proc { |a, b| a }.parameters
p f.curry.parameters
pr = proc { |a, b| [a, b] }
p pr.call([1, 2])
p (pr << g).call(1)
p (pr >> g).call([3, 4])
p (f << g).call(1, 2)
c = proc { |a, b, k| [a, b, k] }
p c.curry[1][2][3]
p c.curry[1, 2][3]
p c.curry[1, 2, 3, 4]
p c.curry(2)[1][2]
p c.curry.lambda?
p proc { |a, b| [a, b] }.curry(1)[7]
p proc { |a, b| [a, b] }.curry(0).call
lc = lambda { |a, b| a + b }
p lc.curry[1][2]
p lc.curry(2)[1][5]
p [lc.curry.lambda?, lc.curry[1].lambda?]
p (f << g).curry.call(3)
p (f >> g).to_proc.call(1)
add = lambda { |a, b| a + b }
inc = add.curry[1]
p [1, 2, 3].map { |x| inc.call(x) }
begin
  lc.curry(3)
rescue ArgumentError => e
  p e.message
end
begin
  lc.curry[1, 2, 3]
rescue ArgumentError => e
  p e.message
end
begin
  (lc >> f).call(1)
rescue ArgumentError => e
  p e.message
end
