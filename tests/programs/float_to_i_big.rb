# known-diff: spinel-float-to-i-bignum
# 段階6（Float）: int64 に収まらない Float を Integer にすると、CRuby は多倍長の整数、
# Spinel は RangeError（float out of Integer range）。意味論は CRuby モード・Spinel モードでそれぞれに合わせる
puts 9.2e18.to_i
puts 1e20.round
