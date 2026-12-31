# keyword_init のある Struct の new に *xs と **h を一緒に渡す（docs/decisions/2027-01-01-argument-rest-stops.md）
def t
  p yield
rescue ArgumentError => e
  p e.class, e.message
end
T = Struct.new(:a, :b, keyword_init: true)
class T; def self.mk(*r, **k) = self.new(*r, **k); end
D = Data.define(:a, :b)
class D; def self.mk(*r, **k) = self.new(*r, **k); end
t { T.mk(5, 6) }
t { T.mk(5) }
t { T.mk(a: 5, b: 6) }
t { T.mk(1, b: 6) }
t { T.mk(1, 2, b: 6) }
t { T.mk(1, 2, 3) }
t { T.mk(c: 3) }
t { T.mk }
t { T.mk(b: 1) }
U = Struct.new(:a, :b, keyword_init: false)
h = {a: 1}
i = {}
xs = [1]
t { U.new(*[], **h) }
t { U.new(5, **h) }
t { U.new(5, **i) }
t { U.new(5, 6, **i) }
t { U.new(5, 6, **h) }
t { U.new(*xs, **i) }
t { U.new(*xs, b: 2, **i) }
