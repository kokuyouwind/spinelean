# to_ary を持つクラスのあるファイルで、値を2つ渡す Enumerator を lazy にする形（docs/decisions/2026-12-29-short-forms.md）
# spinel-refuses: 固定した版の Spinel は lazy の with_index を受けつけない
class Pair
  def to_ary = [1, 2]
end

pairs = [5, 6].each_with_index
p(pairs.lazy.map { |v, i| v + i }.to_a)
p(pairs.lazy.with_index { |v, i| p [v, i] }.map { |v| v }.to_a)
a, b = Pair.new
p a, b
n = 0
[5, 1, 2].slice_when { |x, y| y < x }.each { |r| n += r.size }
p n
