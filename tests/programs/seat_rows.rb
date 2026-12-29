# 客席の表。`Array.new(n)` の n は、計算した数や、読み取ったままの値で決まる（docs/decisions/2026-12-29-array-hash-rest.md）
def seats(n)
  Array.new(n)
end

def report(n)
  row = seats(n)
  puts "#{row.size} seats: #{row.inspect}"
rescue ArgumentError, TypeError, RangeError => e
  puts "#{e.class}: #{e.message}"
end

report(3)
report(0)
report(-1)
report("12")
report(2.9)
report(nil)
report(2**62)
report(2**63)
