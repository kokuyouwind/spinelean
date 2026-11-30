# known-diff: spinel-to_i-overflow
# CRuby は多倍長の整数を返し、Spinel は RangeError（integer overflow parsing）。意味論の Spinel モードも RangeError
puts "1"
puts "9223372036854775808".to_i
