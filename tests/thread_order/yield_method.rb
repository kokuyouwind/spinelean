$l = []
def run = Thread.new { yield }
ts = [run { $l << 1 }, run { $l << 2 }]
ts.each(&:join)
p $l
