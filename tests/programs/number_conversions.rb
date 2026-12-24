# 文字列や Float からの Rational() と Complex()（docs/decisions/2026-12-24-heap-objects.md）
def t; yield; rescue => e; [e.class, e.message]; end
["1/3", " 1/3 ", "1_0/3", "1/0", "0x1", "1.5/2", "1e3/2", ".5", "1/", "-1/3", "1 /3", "", "bad", "1/2/3"].each { |s| p t { Rational(s) } }
p t { Rational(nil) }, t { Rational(:a) }, t { Rational("x", nil) }, t { Rational("bad", 0) }, t { Rational("1", 0) }, t { Rational(1.5, 2) }, t { Rational("2", "4") }, t { Rational(1/0.0, 1) }
x = 3
p t { Rational(x) }, t { Rational(x, 6) }, t { Complex(nil) }, t { Complex("2+3i") }, t { Complex("bad") }, t { Complex(x, 2) }
