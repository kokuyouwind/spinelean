# bin/spinelean check の確認用（make check の spinelean-smoke）。
# NaN どうしの == は両モードで意味論の対象外（CRuby は同じオブジェクトなら要素の == より先に true にする。段階75）。
# 全体の出力の定理は作れない
def pair(n)
  [n, n + 1]
end

puts pair(1).sum
nan = 0.0 / 0.0
puts [nan] == [nan]
