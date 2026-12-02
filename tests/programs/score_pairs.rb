# 段階47: zip・minmax・minmax_by・ブロックの引数の入れ子の分解と Float の step を使う小さなプログラム
names = %w[ann bob cid]
scores = [72, 95, 64]
pairs = names.zip(scores)
pairs.each { |(n, s)| puts "#{n}: #{s}" }
lo, hi = scores.minmax
puts "range: #{lo}..#{hi}"
p pairs.minmax_by { |(_, s)| s }
p({ "a" => 3, "b" => 4 }.each_with_object([]) { |(k, v), memo| memo << k * v })
0.0.step(0.3, 0.1) { |x| p x }
