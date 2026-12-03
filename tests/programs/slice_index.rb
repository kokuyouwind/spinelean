# 段階76: chunk_while・slice_when の Enumerator の each_with_index
# 1ずつ増える並びを番号つきで出す
def show_steps(xs)
  xs.chunk_while { |a, b| b == a + 1 }.each_with_index { |r, i| puts "#{i}: #{r.first}..#{r.last}" }
end

# 減ったところで区切り、区切りの番号と長さを出す
def show_rises(xs)
  xs.slice_when { |a, b| b < a }.each_with_index { |r, i| puts "#{i}: #{r.size}" }
end

show_steps([1, 2, 3, 5, 6, 9])
show_steps([])
show_rises([1, 4, 2, 3, 5, 0])
show_rises([7])
