# Struct の new に *xs と **h を一緒に渡す（docs/decisions/2027-01-01-argument-rest-stops.md）
def t
  p yield
rescue ArgumentError => e
  p e.class, e.message
end
T = Struct.new(:a, :b)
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
t { T.mk({a: 3}) }
t { T.mk }
t { T.mk(b: 1) }
