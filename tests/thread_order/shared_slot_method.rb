# 待つ前に、メソッドの中で配列を見る
RES = Array.new(3)
def fill(k) = RES[k] = k * 2
def show = RES[0]
ts = 3.times.map { |k| Thread.new { fill(k) } }
p show
ts.each(&:join)
p show
