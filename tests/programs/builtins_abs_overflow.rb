# known-diff: spinel-int64-overflow
# 段階34: int64 の最小値の abs は 2**63 になり、Spinel では RangeError（integer overflow in abs）
def min_int
  -9223372036854775807 - 1
end
puts min_int.abs
