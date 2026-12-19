# lean-out-of-model: spinel
# Bignum を代入したことのある変数は、Spinel では int64 に収まる値でも Bignum の型で計算し、RangeError にならない。
# 意味論は値で決めるので RangeError にし、rescue がそれを受け止めると Spinel と違う出力になる。そこで int64 の外のリテラルと
# rescue・ensure の両方を含むプログラムは、Spinel モードでは結果ごと対象外にする（docs/decisions/2026-12-18-bignum.md）
x = 18446744073709551616
x = 3
begin
  x = x * 4611686018427387904
rescue RangeError
  puts "RangeError"
end
puts x
