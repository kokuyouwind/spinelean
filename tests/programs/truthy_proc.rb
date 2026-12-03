# 段階67: 真偽値以外を返すブロック（Proc）を chunk_while・slice_when に渡す
# 同じ値が続く区切りの数。ブロックは a == b なら a（Integer。0 も真）、そうでなければ false を返す
def count_same_runs(xs)
  n = 0
  xs.chunk_while { |a, b| a == b && a }.each { |_r| n += 1 }
  n
end

# 下がるところで切った区切りの数。ブロックは下がったら b（Integer）、そうでなければ nil を返す
def count_desc_cuts(xs)
  n = 0
  xs.slice_when { |a, b| b if b < a }.each { |_r| n += 1 }
  n
end

p count_same_runs([0, 0, 1, 1, 1, 2])
p count_same_runs([])
p count_desc_cuts([5, 1, 2, 9, 3, 0, 4])
p count_desc_cuts([3])
p [0, 0, 5, 5, 0].chunk_while { |a, b| a == b && a }.to_a
p [3, 1, 2, 0].slice_when { |a, b| b if b < a }.map { |r| r.size }
p [1, 2, 3].chunk_while { |a, b| nil }.to_a
