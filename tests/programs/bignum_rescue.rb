# Bignum を代入したことのある変数は、Spinel では int64 に収まる値でも Bignum の型で計算し、RangeError にならない。
# rescue の本体であふれても CRuby と同じ値になる（docs/decisions/2026-12-25-int-overflow.md）
x = 18446744073709551616
x = 3
begin
  x = x * 4611686018427387904
rescue RangeError
  puts "RangeError"
end
puts x
