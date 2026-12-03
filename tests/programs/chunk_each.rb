# 段階60: ブロックを覚える chunk・chunk_while・slice_when の Enumerator（.to_a をすぐにつけない形）
# 同じ値が続く長さ（連長）を数える。キーのブロックは要素の値そのもの
def run_lengths(xs)
  out = []
  xs.chunk { |x| x }.each { |k, v| out << [k, v.size] }
  out
end

# 同じ余りが続く区切りのうち、いちばん長いものの長さ
def longest_run(xs, m)
  best = 0
  xs.chunk { |x| x % m }.each { |_k, v| best = v.size if v.size > best }
  best
end

# 偶奇が同じものの区切りの数
def count_runs(xs)
  n = 0
  xs.chunk { |x| x.even? }.each { |_k, _v| n += 1 }
  n
end

p run_lengths([1, 1, 2, 3, 3, 3, 1])
p run_lengths([])
p longest_run([3, 6, 1, 4, 7, 2, 5], 3)
p count_runs([2, 4, 1, 3, 6])

e = [1, 2, 4, 5, 7].chunk_while { |a, b| b == a + 1 }
e.each { |r| puts r.join("-") }
p e.map { |r| r.size }
p [1, 3, 4, 8, 9].slice_when { |a, b| b > a + 1 }.map { |r| r.sum }

p (1..6).chunk { |x| x / 3 }.map { |k, v| [k, v] }

# 何度回しても同じ区切り
words = %w[apple avocado banana cherry cranberry]
by_letter = words.chunk { |w| w[0] }
p by_letter.map { |c, ws| "#{c}:#{ws.size}" }
p by_letter.to_a.length
p [1, 2, 3].chunk { |x| x > 1 }.each_with_index.map { |(k, v), i| [i, k, v.size] }
