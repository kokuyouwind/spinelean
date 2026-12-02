# 段階50: Enumerator（ブロックなしの each・map・each_with_index・each_slice・times など）と with_index、chunk、
# Integer と Float の混ざった配列の min・max・sort
words = %w[apple avocado banana blueberry cherry]
p words.each_with_index.map { |w, i| "#{i}:#{w}" }
p words.map.with_index(1) { |w, i| w.length * i }
p words.chunk { |w| w[0] }.to_a
p words.each_slice(2).map { |pair| pair.join("+") }
p words.select.with_index { |w, i| i.even? }

scores = [72, 95.5, 64, 88, 95.5]
p scores.min, scores.max
p [3, 1.5, 2, -0.5].sort

runs = [1, 2, 4, 5, 6, 9]
p runs.chunk_while { |a, b| b == a + 1 }.to_a.map { |r| r.size }
p runs.each_cons(2).map { |a, b| b - a }
p 4.times.map { |i| i * i }
p 3.upto(5).with_index.to_a
p "abc".each_char.with_index.map { |c, i| c * (i + 1) }

h = { "x" => 1, "y" => 2 }
h.each.with_index { |(k, v), i| puts "#{i} #{k}=#{v}" }
e = (1..7).each_slice(3)
p e.to_a
p e.first
p [0, 1, 3, 0, 2, 4].chunk { |x| x.zero? ? 0 : x.odd? }.to_a
