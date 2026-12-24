S = Struct.new(:v)
c = S.new(1)
t = Thread.new { c.v }
c.v = 2
p t.value
