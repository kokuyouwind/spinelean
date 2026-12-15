# min_by(n)・max_by(n)（ブロックつき）と、ブロックなしの min_by(n).to_a（docs/decisions/2026-12-15-enumerator-lazy.md）
xs = [5, 3, 8, 1, 9, 2]
p(xs.min_by(2) { |v| -v })
p(xs.max_by(2) { |v| v % 7 + v * 10 })
p(xs.min_by(0) { |v| v })
p(xs.min_by(10) { |v| v })
p(xs.max_by(1) { |v| v })
p((1..6).max_by(3) { |v| -v })
p((1..6).min_by(2) { |v| (v - 3) * (v - 3) * 10 + v })
p({ a: 2, b: 1, c: 3 }.min_by(2) { |k, v| v })
p({ a: 2, b: 1, c: 3 }.max_by(1) { |k, v| k.to_s })
p(xs.each.min_by(2) { |v| v })
p(%w[pear fig apple].min_by(2) { |s| s })
p(%w[pear fig apple].max_by(2) { |s| s.length })
p(xs.min_by(nil) { |v| v })
p(xs.min_by(2).to_a)
p(xs.max_by(3).to_a)
p((1..4).min_by(1).to_a)
p({ a: 1, b: 2 }.max_by(1).to_a)
p(xs.each_with_index.min_by(1).to_a)
n = 0
p(xs.min_by(2) { |v| n += 1; v })
p(n)
begin
  xs.min_by(-1) { |v| v }
rescue ArgumentError => e
  puts e.message
end
