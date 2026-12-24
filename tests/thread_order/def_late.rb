def f = 1
t = Thread.new { f }
def f = 2
p t.value
