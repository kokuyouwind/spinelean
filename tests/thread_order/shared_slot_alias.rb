# 待つ前に、番号ごとに書く配列を別の名前で見る
out = [nil] * 3
out2 = Array.new(3)
b = out2
ts = 3.times.map { |k| Thread.new { out2[k] = k } }
p b
ts.each(&:join)
p b
