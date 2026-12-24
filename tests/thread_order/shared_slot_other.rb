# ほかのスレッドの番号を読む
out = [1, 2]
ts = 2.times.map { |k| Thread.new { out[k] = out[1 - k] } }
ts.each(&:join); p out
