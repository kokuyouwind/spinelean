# 2本のスレッドが同じブロックの引数に書く
ts = 2.times.map { |n| a = Thread.new { n += 1; n }; b = Thread.new { n }; [a, b] }
p ts.flatten.map(&:value)
