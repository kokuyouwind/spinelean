# 2つの番号が同じ中身を指す
a = [0]
out = [a, a]
ts = 2.times.map { |k| Thread.new { v = out[k]; v << k; v[0] += 1 } }
ts.each(&:join); p out
