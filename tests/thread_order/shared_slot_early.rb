# 待つ前に、番号ごとに書く配列を見る
m = Mutex.new
got = []
ts = 4.times.map { |i| Thread.new { m.synchronize { got << i } } }
p got.size
ts.each(&:join)
p got.sort
