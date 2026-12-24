$l = []
def run(&b) = Thread.new { b.call }
ts = [run { $l << 1 }, run { $l << 2 }]
ts.each(&:join)
p $l
