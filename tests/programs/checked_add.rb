# known-diff: spinel-int64-overflow
# 和が 64 ビットに収まらなければ nil にする足し算。CRuby の整数はあふれないので、いつも和になる
def checked_add(a, b)
  a + b
rescue RangeError
  nil
end

p checked_add(2, 3)
p checked_add(9223372036854775806, 1)
p checked_add(9223372036854775807, 1)
p checked_add(-9223372036854775807, -2)
