# 番号と末尾で、同じ場所に書く
out = Array.new(2)
ts = 2.times.map { |k| Thread.new { out[k] = k; out[-1] = 5 } }
ts.each(&:join)
p out
