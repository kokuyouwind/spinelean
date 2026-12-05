# spinel-bug: reports/2026-12-05-range-last-arg-order.md
# 空の Range の last(-1) は CRuby では []（負の n を調べる前に返す）。Spinel は ArgumentError。
p (5..1).last(-1)
begin
  (1..).last(-1)
rescue RangeError
  puts "RangeError"
rescue ArgumentError
  puts "ArgumentError"
end
