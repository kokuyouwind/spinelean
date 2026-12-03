# 段階61: ブロックを覚える chunk_while・slice_when の Enumerator の each（.to_a をすぐにつけない形）
# 同じ値が続く区切りの数（chunk_while で、となりが等しいあいだ続ける）
def count_equal_runs(xs)
  n = 0
  xs.chunk_while { |a, b| a == b }.each { |_r| n += 1 }
  n
end

# 下がるところで切った区切りの長さの合計（いつも要素の数になる）
def total_slice_size(xs)
  t = 0
  xs.slice_when { |a, b| b < a }.each { |r| t += r.size }
  t
end

# いちばん長い、増えていく区切りの長さ
def longest_ascending(xs)
  best = 0
  xs.slice_when { |a, b| b <= a }.each { |r| best = r.size if r.size > best }
  best
end

p count_equal_runs([1, 1, 2, 3, 3, 3, 1])
p count_equal_runs([])
p total_slice_size([5, 1, 2, 9, 3, 4])
p total_slice_size([])
p longest_ascending([3, 1, 2, 5, 4, 6, 7, 8, 0])
p longest_ascending([2, 2, 2])
e = [4, 3, 3, 7, 8, 8].slice_when { |a, b| a != b }
e.each { |r| puts r.inspect }
p e.map { |r| r.first * r.size }
p [1, 2, 4, 9, 10, 11, 12].chunk_while { |a, b| b == a + 1 }.select { |r| r.size > 1 }
