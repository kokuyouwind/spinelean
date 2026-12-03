# spinel-bug: reports/2026-12-03-chunk-special-keys.md
# 段階76: 予約された Symbol のキーの RuntimeError（chunk の Enumerator の reject・each_with_index・take_while・drop_while）
# 負の数のキーを予約された Symbol :_neg にした、偶奇の区切りのうち奇数の区切り
def odd_runs(xs)
  xs.chunk { |x| x < 0 ? :_neg : x.even? }.reject { |k, _v| k }
end

# 同じ区切りを番号つきで出す
def show_runs(xs)
  xs.chunk { |x| x < 0 ? :_neg : x.even? }.each_with_index { |r, i| puts "#{i}: #{r[0]} #{r[1].size}" }
end

# 同じ区切りを、長さ3未満のあいだ集める
def short_prefix(xs)
  xs.chunk { |x| x < 0 ? :_neg : x.even? }.take_while { |_k, v| v.size < 3 }
end

# 同じ区切りを、奇数の区切りのあいだ捨てる
def drop_odd(xs)
  xs.chunk { |x| x < 0 ? :_neg : x.even? }.drop_while { |k, _v| !k }
end

p odd_runs([1, 3, 2, 5, 4])
begin
  p odd_runs([1, 3, 2, -1, 4])
rescue RuntimeError => e
  puts e.message
end
show_runs([1, 3, 2, 4, 6, 5])
begin
  show_runs([1, 2, 2, -3])
rescue RuntimeError => e
  puts e.message
end
p short_prefix([1, 2, 4, 6, 3])
begin
  p short_prefix([1, 2, 4, -6])
rescue RuntimeError => e
  puts e.message
end
p drop_odd([1, 3, 2, 5])
begin
  p drop_odd([1, 3, 2, 5, -1])
rescue RuntimeError => e
  puts e.message
end
