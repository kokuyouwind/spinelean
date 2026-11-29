# known-diff: spinel-int64-overflow
# int64 の最小値 / -1 は 2**63 になり、Spinel では / も RangeError。
def dec(a)
  a - 1
end

puts(dec(-9223372036854775807) / -1)
