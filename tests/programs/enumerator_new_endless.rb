# 終わりのない Enumerator.new から、first(n) ではじめの n 個を取る。
# どんな初めの値・増える値・個数でも、等間隔に並んだ n 個の配列になることを証明する（lean/SpinelSem/Specs/EnumeratorNewEndless.lean）
def count_up(from, step, n)
  numbers = Enumerator.new do |y|
    x = from
    while true
      y << x
      x += step
    end
  end
  numbers.first(n)
end

p count_up(3, 4, 5)
p count_up(0, -2, 3)
p count_up(7, 1, 1)
