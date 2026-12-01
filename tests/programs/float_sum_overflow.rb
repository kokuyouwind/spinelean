# 段階20: Integer の途中の和があふれると、後に Float があっても Spinel は RangeError（CRuby は Bignum のまま double にする）
# known-diff: spinel-int64-overflow
puts [4611686018427387904, 4611686018427387904, 0.5].sum
