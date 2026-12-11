# spinel-bug: reports/2026-12-11-ceildiv-intermediate-overflow.md
# Integer#ceildiv の結果は int64 に収まるのに、Spinel は途中の値（-div(0 - other)）のあふれで RangeError にする
# （CRuby は -9223372036854775808 と 0 を表示する）
m = -9223372036854775807 - 1
begin
  p m.ceildiv(1)
rescue RangeError => e
  puts "RangeError"
end
begin
  p 5.ceildiv(m)
rescue RangeError => e
  puts "RangeError"
end
