# 段階28: p でデバッグ出力しながら計算する（p は値をそのまま返すので、式の途中に挟める）。
# tri(n) は 1 + 2 + ... + n を再帰で計算し、途中の和を小さい方から1行ずつ出す
def tri(n)
  if n == 0
    0
  else
    p(n + tri(n - 1))
  end
end

puts tri(4)
pair = p "tri", tri(2)
puts pair.length
