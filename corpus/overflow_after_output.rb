# known-diff: spinel-int64-overflow
# 1行目は int64 に収まり、2行目で Spinel だけ RangeError。それまでの出力は残る。
def f(n)
  n * 1000000000
end

puts f(3)
puts f(f(f(3)))
