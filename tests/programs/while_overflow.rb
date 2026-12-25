# known-diff: spinel-int64-overflow
# 昇格のパターンに当たらない加算は、while の中でも Spinel は RangeError になる（docs/decisions/2026-12-25-int-overflow.md）
def f(n)
  y = 1
  while y < n
    y = y + 4611686018427387904
  end
  y
end
puts f(9223372036854775806)
