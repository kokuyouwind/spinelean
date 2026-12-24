class C; attr_accessor :v; end
c = C.new
c.v = 1
t = Thread.new { c.v }
c.v = 2
p t.value
