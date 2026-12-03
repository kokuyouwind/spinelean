# 段階65: ブロックを覚える chunk_while・slice_when の Enumerator の map・select・reject・to_a・filter_map
# 同じ値が続く区切りの長さ（ランレングス）
def run_lengths(xs)
  xs.chunk_while { |a, b| a == b }.map { |r| r.size }
end

# 増えていく区切りのうち、2つ以上続くもの
def long_ascents(xs)
  xs.slice_when { |a, b| b <= a }.select { |r| r.size >= 2 }
end

# 1つだけの区切りを除いたもの（同じ値が2つ以上続く区切り）
def repeated_runs(xs)
  xs.chunk_while { |a, b| a == b }.reject { |r| r.size < 2 }
end

# 区切りの一覧（Enumerator を変数に入れてから to_a）
def ascents_of(xs)
  e = xs.slice_when { |a, b| b <= a }
  e.to_a
end

# 2つ以上続く区切りの長さだけ（filter_map）
def repeat_counts(xs)
  xs.chunk_while { |a, b| a == b }.filter_map { |r| r.size if r.size >= 2 }
end

p run_lengths([1, 1, 2, 3, 3, 3])
p run_lengths([])
p long_ascents([3, 1, 2, 5, 4, 6, 0])
p repeated_runs([7, 7, 8, 9, 9, 9, 1])
p ascents_of([5, 1, 2, 2, 3])
p repeat_counts([4, 4, 4, 5, 6, 6])
p [1, 2, 3, 5, 6].slice_when { |a, b| b != a + 1 }.filter_map { |r| r.first if r.size > 1 }
p [1, 1, 2, 3, 3].chunk { |x| x.odd? }.filter_map { |k, v| v.size if k }
