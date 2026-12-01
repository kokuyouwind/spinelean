# known-diff: spinel-int64-overflow
# 段階12: return の値の計算で整数があふれる（Spinel は RangeError、CRuby は多倍長）。return の前の出力は残る
def big(x)
  puts "start"
  return x * x if x > 0
  0
end
puts big(3)
puts big(4000000000)
