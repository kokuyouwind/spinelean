# 段階56: 値を使う位置の loop は、StopIteration で終わるとその result（next なら each の値）を返す。
# next の一般の仕様と、値を使う loop の一般の仕様（loop_value）から、どんな配列でもその配列そのものを返すことを証明する
# （lean/SpinelSem/Specs/LoopResult.lean）
def drain(xs)
  e = xs.each
  loop do
    e.next
  end
end

ys = [3, 1, 4]
zs = drain(ys)
zs << 5
p ys
p drain([])
p drain(%w[a b])
