# spinel-bug: reports/2026-12-03-chunk-special-keys.md
# 段階74: キーつき chunk の Enumerator の each_with_index・filter_map と、予約された Symbol のキーの RuntimeError（to_a・select・partition）
# 偶数の並びを番号つきで出す（奇数は nil のキーで捨てる）
def show_even_runs(xs)
  xs.chunk { |x| x.even? ? :even : nil }.each_with_index { |r, i| puts "#{i}: #{r[0]} #{r[1].size}" }
end

# 偶数の並びのうち長さ2以上のものの長さ（奇数は :_separator のキーで捨てる）
def long_even_sizes(xs)
  xs.chunk { |x| x.even? ? :even : :_separator }.filter_map { |_k, v| v.size if v.size >= 2 }
end

# 負の数のキーを予約された Symbol :_neg にした、偶奇の区切り。負の数があれば RuntimeError
def runs_of(xs)
  e = xs.chunk { |x| x < 0 ? :_neg : x.even? }
  e.to_a
end

# 同じ区切りのうち偶数の区切り
def even_runs(xs)
  xs.chunk { |x| x < 0 ? :_neg : x.even? }.select { |k, _v| k }
end

# 同じ区切りを長さ2以上とそれ以外に分ける
def split_runs(xs)
  xs.chunk { |x| x < 0 ? :_neg : x.even? }.partition { |_k, v| v.size >= 2 }
end

show_even_runs([1, 2, 4, 3, 6, 5, 8, 10, 12])
show_even_runs([1, 3])
p long_even_sizes([2, 4, 1, 6, 3, 8, 10, 12])
p long_even_sizes([])
p runs_of([1, 3, 2, 4, 6])
begin
  p runs_of([1, 3, 2, -1, 4])
rescue RuntimeError => e
  puts e.message
end
p even_runs([1, 3, 2, 4, 5])
begin
  p even_runs([2, 4, 1, -5])
rescue RuntimeError => e
  puts e.message
end
p split_runs([1, 3, 2, 5, 7, 9, 4])
begin
  p split_runs([1, 3, 2, -1])
rescue RuntimeError => e
  puts e.message
end
