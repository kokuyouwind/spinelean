# bin/balas check の確認用（make check の balas-smoke）。
# 違う配列どうしの == は両モードで意味論の対象外。全体の出力の定理は作れない
def pair(n)
  [n, n + 1]
end

puts pair(1).sum
puts pair(1) == pair(1)
