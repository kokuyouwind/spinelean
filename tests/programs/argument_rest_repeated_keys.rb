# 同じキーを2回書いて、**h も渡す（docs/decisions/2027-01-01-argument-rest-stops.md）
def f(**k) = p(k)
def l(x) = (print x; x)
f(a: l(1), b: l(2), a: l(3), **{c: 1})
f(a: l(1), b: l(2), a: l(3))
f(**{c: 1}, a: l(1), b: l(2), a: l(3))
f(a: 1, b: 2, a: 3, **{b: 1}, b: 4, a: 7, b: 9)
f(a: 1, **{b: 1}, a: 7)
p({a: l(1), b: l(2), a: l(3), **{c: 1}})
p({a: l(1), b: l(2), a: l(3)})
h={}
f(a: 1, b: 2, a: 3, **h)
f(a: 1, b: 2, a: 3, **nil)
