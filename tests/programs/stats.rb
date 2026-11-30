# 段階6（Float）の目標プログラム: 整数の配列の平均と分散を Float で求める。
# 定理は lean/SpinelSem/FloatExamples.lean（平均は「整数の和を Float にして要素数で割った値」ちょうど、など）。
def average(xs)
  sum = 0
  xs.each { |x| sum = sum + x }
  sum.to_f / xs.size
end

def variance(xs)
  m = average(xs)
  acc = 0.0
  xs.each { |x| d = x - m; acc = acc + d * d }
  acc / xs.size
end

puts average([1, 2, 3, 4])
puts average([10, 20, 25])
puts variance([2, 4, 4, 4, 5, 5, 7, 9])
puts variance([10, 20, 25])
puts average([])
