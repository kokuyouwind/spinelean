# 段階106: ブロックの値が状態によって決まる map.with_index（外の変数・新しい配列・外の配列の書き換え）

# 外の変数に足していき、その時点の和を集める（重みつきの累積和）
def running(xs)
  t = 0
  xs.map.with_index(1) { |x, i| t += x * i }
end

# 添字と要素の組を新しい配列にして集める
def pairs(xs)
  xs.map.with_index { |x, i| [i, x] }
end

# 外の配列に添字を書き足しながら、要素を 2 倍にする
def doubled_log(xs, log)
  xs.map.with_index { |x, i| log << i; x * 2 }
end

p running([3, 1, 4, 1, 5])
p running([])
p pairs([7, 8, 9])
p pairs([])
log = []
p doubled_log([5, 6], log)
p log


