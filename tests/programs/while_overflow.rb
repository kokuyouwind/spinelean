# lean-out-of-model: spinel
# known-diff: spinel-int64-overflow
# 昇格のパターンに当たらない加算は、Spinel でも RangeError になる。ただし意味論は
# どの変数が昇格するかを定めないので、while を含むプログラムのオーバーフローは一律に対象外にする。
def f(n)
  y = 1
  while y < n
    y = y + 4611686018427387904
  end
  y
end
puts f(9223372036854775806)
