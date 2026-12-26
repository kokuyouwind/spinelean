# 自作のクラスも chunk という名前のメソッドを持つとき、配列の chunk のブロックが外の変数を読む形
# （docs/decisions/2026-12-25-class-value-calls.md）
class Splitter
  def chunk(*sizes) = [:own, sizes]
end

def runs_by(xs, m)
  out = []
  xs.chunk { |x| x % m }.each { |key, run| out << [key, run] }
  out
end

p runs_by([3, 6, 1, 4, 5], 3)
p Splitter.new.chunk(1, 2) { |x| x }
gap = 2
p [1, 2, 5, 6, 9].slice_when { |a, b| b - a > gap }.map(&:sum)
