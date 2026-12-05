# spinel-bug: reports/2026-12-05-beginless-range-first.md
# 始まりのない Range の first(n) は CRuby では RangeError。Spinel は int64 の最小値から数えた配列を返す。
begin
  p (..3).first(1)
rescue RangeError => e
  puts "RangeError: #{e.message}"
end
