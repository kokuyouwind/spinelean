# メソッドに渡して取っておいた配列を、待つ前に見る
def f(x) = $g = x
out = [0, 0]
f(out)
ts = 2.times.map { |k| Thread.new { out[k] = k + 1 } }
p $g
ts.each(&:join)
p out
