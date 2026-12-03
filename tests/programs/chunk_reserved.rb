# spinel-bug: reports/2026-12-03-chunk-special-keys.md
# 段階73: chunk のブロックが _ で始まるほかの Symbol を返すと RuntimeError（symbols beginning with an underscore are reserved）
# 負の数のキーを :_neg（予約された Symbol）にした、偶奇の区切りの長さ。負の数があれば RuntimeError
def run_sizes(xs)
  xs.chunk { |x| x < 0 ? :_neg : x.even? }.map { |_k, v| v.size }
end

# 区切りを1つずつ出す。負の数があれば、それまでに閉じた区切りを出したあと RuntimeError
def show_runs(xs)
  xs.chunk { |x| x < 0 ? :_neg : x.even? }.each { |k, v| puts "#{k}: #{v.size}" }
end

p run_sizes([1, 3, 2, 4, 6])
begin
  p run_sizes([1, 3, 2, -1, 4])
rescue RuntimeError => e
  puts e.message
end
begin
  show_runs([1, 3, 2, 4, -5, 7])
rescue RuntimeError => e
  puts e.message
end
