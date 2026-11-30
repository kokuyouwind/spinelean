# 段階10: 複合代入の結果が int64 を超える（Spinel は RangeError、CRuby は Bignum）
# known-diff: spinel-int64-overflow
x = 9223372036854775807
puts "before"
x += 1
puts x
