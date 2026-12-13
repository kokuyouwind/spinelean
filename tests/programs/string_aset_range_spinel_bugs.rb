# spinel-bug: reports/2026-12-13-str-aset-range-before-start.md
# Spinel は s[r] = t の Range の始まりが先頭より前でも RangeError にしないことがある
x = +"ab"
r = begin
  x[-3..5] = "Z"
rescue RangeError
  :range_error
end
p r
p x
x = +"ab"
r = begin
  x[-4...] = "lo"
rescue RangeError
  :range_error
end
p r
p x
