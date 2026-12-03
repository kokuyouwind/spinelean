# 段階69: chunk・chunk_while・slice_when の Enumerator の take_while
# 先頭から続く、偶奇が同じものが2つ以上並ぶ区切り（chunk の Enumerator の take_while）
def long_head_runs(xs)
  xs.chunk { |x| x.even? }.take_while { |_k, v| v.size >= 2 }
end

# 先頭から続く、長さ2以上の増えていく区切り（slice_when の Enumerator の take_while）
def long_ascent_prefix(xs)
  xs.slice_when { |a, b| b <= a }.take_while { |r| r.size >= 2 }
end

p long_head_runs([2, 4, 1, 3, 5, 6])
p long_head_runs([2, 1, 1])
p long_head_runs([])
p long_ascent_prefix([1, 2, 5, 3, 4, 2, 1, 7])
p long_ascent_prefix([3, 2, 1])
p long_ascent_prefix([1, 2, 3])
p [1, 1, 2, 2, 3, 4, 4].chunk_while { |a, b| a == b }.take_while { |r| r.size >= 2 }
p [1, 3, 2, 4, 5].chunk { |x| x.odd? }.take_while { |r| r[0] }
p [5, 6, 1, 2].slice_when { |a, b| b < a }.take_while { |r| r.sum > 3 }
calls = 0
p [1, 2, 4, 3, 5, 0].slice_when { |a, b| b < a }.take_while { |r| calls += 1; r.size >= 3 }
p calls
