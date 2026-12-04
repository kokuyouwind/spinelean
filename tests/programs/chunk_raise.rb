# 段階87: chunk のブロックが例外を起こすときの to_a・select・partition（docs/decisions/2026-12-05-chunk-raise-more.md）
# 例外の前に閉じた区切りをブロックに渡すかどうかは CRuby と Spinel で違う（reports/2026-12-04-slice-when-eager-raise.md）ので、
# select・partition のブロックは出力を変えない形にする

# 偶奇の区切り。負の数があれば ArgumentError
# （`xs.chunk { ... }.to_a` とすぐに書くと区切りを先に作る別の読み方になるので、Enumerator を変数に入れてから to_a で回す）
def runs(xs)
  e = xs.chunk { |x|
    raise ArgumentError, "negative" if x < 0
    x.even?
  }
  e.to_a
end

# 偶数の区切りだけ
def even_runs(xs)
  xs.chunk { |x|
    raise ArgumentError, "negative" if x < 0
    x.even?
  }.select { |k, _v| k }
end

# 偶数の区切りと奇数の区切り
def split_runs(xs)
  xs.chunk { |x|
    raise ArgumentError, "negative" if x < 0
    x.even?
  }.partition { |k, _v| k }
end

p runs([2, 4, 1, 3, 6])
p even_runs([2, 4, 1, 3, 6])
p split_runs([1, 2, 2, 5])
[[1, -1], [2, 4, 1, -3, 5], [-2]].each do |xs|
  begin
    p runs(xs)
  rescue ArgumentError => e
    puts "runs: #{e.message}"
  end
  begin
    p even_runs(xs)
  rescue ArgumentError => e
    puts "even_runs: #{e.message}"
  end
  begin
    p split_runs(xs)
  rescue ArgumentError => e
    puts "split_runs: #{e.message}"
  end
end
