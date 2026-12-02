# 段階48: 引数が2つ以上のブロックが配列1つを受け取って分解する形、chunk_while・slice_when（to_a まで）、String の配列の min・max・minmax・sort
pairs = [[1, 2], [3, 4], [5, 6]]
p pairs.map { |a, b| a * b }
pairs.each { |a, b| puts "#{a}-#{b}" }
p pairs.select { |a, b| a + b > 5 }
p pairs.reject { |a, b| a == 3 }
p pairs.sum { |a, b| a * b }
p pairs.count { |a, b| b.even? }
p pairs.find { |a, b| b > 3 }
p pairs.any? { |a, b| a > 4 }
p pairs.all? { |a, b| a < b }
p pairs.sort_by { |a, b| -b }
p pairs.min_by { |a, b| b - a * 2 }
p pairs.group_by { |a, b| a % 4 }
p pairs.filter_map { |a, b| a + b if a > 1 }
p pairs.partition { |a, b| a > 2 }
p pairs.flat_map { |a, b| [b, a] }
pairs.each_with_index { |(a, b), i| puts a + b + i }
p [[1, 2, 3], [4]].map { |a, b| [a, b] }
p [[1], 2, nil, "s"].map { |a, b| [a, b] }
p [[1, 2]].map { |a, b, c| c }
p [[[1, 2], 3]].map { |a, b| a }
p [[1, [2, 3]]].map { |a, (b, c)| a + b + c }
p((1..3).map { |a, b| [a, b] })
h = { "x" => 1, "y" => 2 }
h.each { |k, v, w| p [k, v, w] }
h.each { puts "-" }
p h.map { |k, v| "#{k}=#{v}" }
p h.select { |k, v| v > 1 }
p h.min_by { |k, v| -v }
p h.sort_by { |k, v| -v }
m = [[1, 2], [3, 4]]
p m.map { |a, b| m << [9, 9] if m.size < 3; a + b }
p m.size

runs = [1, 2, 4, 9, 10, 11, 12, 15, 16, 19]
p runs.chunk_while { |a, b| b == a + 1 }.to_a
p runs.slice_when { |a, b| b != a + 1 }.to_a
p runs.slice_when { |a, b| b > a + 2 }.to_a.map { |c| c.sum }
p [].chunk_while { |a, b| true }.to_a
p [3].slice_when { |a, b| true }.to_a
p [1, 1, 2, 3, 3].chunk_while { |a, b| a == b }.to_a
p((1..7).slice_when { |a, b| b % 3 == 0 }.to_a)
p({ 1 => 2, 2 => 3, 5 => 1 }.chunk_while { |x, y| y[0] == x[0] + 1 }.to_a)
n = 0
p [5, 4, 6, 7].chunk_while { |a, b| n += 1; puts "#{a}<#{b}"; b == 7 ? false : a < b }.to_a
p n
p [[1, 2], [2, 3], [7, 8]].chunk_while { |(a, b), (c, d)| b == c }.to_a

words = %w[pear apple fig banana Apple]
p words.min, words.max, words.minmax, words.sort
p [].minmax, ["only"].minmax
p %w[ab a abc b].sort
p %w[b a].sort.first
p %w[zz z zzz].min
