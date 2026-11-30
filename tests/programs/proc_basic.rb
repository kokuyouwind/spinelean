# Proc の基本（段階8。docs/decisions/2026-11-30-proc.md）: 変数を参照でとらえる・lambda・Proc.new・->・&blk・next
count = 0
inc = proc { count = count + 1 }
inc.call
inc.call
puts count

def make_counter
  n = 0
  [proc { n = n + 1 }, proc { n }]
end
pair = make_counter
a = pair[0]
g = pair[1]
a.call
a.call
puts g.call

l = lambda { |x| x * 2 }
puts l.call(21)
q = proc { |x, y| "#{x},#{y}" }
puts q.call(1)
puts q.call(1, 2, 3)
puts q.call([4, 5])
f = ->(x) { x + 1 }
puts f.call(1)
r = Proc.new { |x| x }
puts r.call(7)
nn = proc { |x|
  next 10 if x > 0
  20
}
puts nn.call(1)
puts nn.call(0)

def apply(x, &blk)
  blk.call(x)
end
puts apply(5) { |v| v * 3 }

def maybe(&b)
  if b
    b.call(1)
  else
    0
  end
end
puts maybe
puts maybe { |z| z + 100 }

t = 0
def twice(&b)
  b.call
  b.call
end
twice { t = t + 5 }
puts t
puts apply(4, &l)

procs = []
3.times { |i| procs.push(proc { i * 10 }) }
puts procs[2].call
puts procs[0].call
x = 1
pp2 = proc { x }
x = 2
puts pp2.call

ps = []
i = 0
while i < 3
  j = i
  ps.push(proc { j })
  i = i + 1
end
puts ps[0].call

def keep(&b)
  b
end
s = 0
pr = keep { |v| s = s + v }
pr.call(3)
pr.call(4)
puts s
lb = lambda { |v|
  break v * 2 if v > 5
  v
}
puts lb.call(10)
puts lb.call(1)
