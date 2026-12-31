# Data の new に *xs と **h を一緒に渡す（docs/decisions/2027-01-01-argument-rest-stops.md）
D = Data.define(:a, :b)
class D; def self.mk(*r, **k) = self.new(*r, **k); end
def t
  p yield
rescue ArgumentError => e
  p e.class, e.message
end
t { D.mk(1, 2) }
t { D.mk(a: 3, b: 4) }
t { D.mk(1) }
t { D.mk }
t { D.mk(1, 2, 3) }
t { D.mk(1, b: 2) }
t { D.mk(1, 2, 3, b: 2) }
t { D.mk({a: 1, b: 2}) }
t { D.mk(b: 2) }
t { D.mk(b: 2, a: 3, c: 3) }
h = {b: 1}
i = {}
p D.new(1, 2, **i)
p((D.new(1, **h) rescue $!.message))
p((D.new(1, b: 3) rescue $!.message))
xs = [1, 2]
p D.new(*xs, **i), D.new(0, *[5], **i)
