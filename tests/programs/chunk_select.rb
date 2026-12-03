# 段階64: ブロックを覚える chunk の Enumerator の select・reject・to_a
# 偶奇が同じものが2つ以上続く区切り
def long_runs(xs)
  xs.chunk { |x| x.even? }.select { |_k, v| v.size >= 2 }
end

# 奇数の区切り（偶数の区切りを除いたもの）
def odd_runs(xs)
  xs.chunk { |x| x.even? }.reject { |k, _v| k }
end

# 区切りの一覧（Enumerator を変数に入れてから to_a）
def runs_of(xs)
  e = xs.chunk { |x| x.even? }
  e.to_a
end

p long_runs([2, 4, 1, 3, 5, 6])
p long_runs([])
p odd_runs([2, 4, 1, 3, 5, 6])
p runs_of([1, 1, 2, 3])
p runs_of([7, 9, 8]).size
