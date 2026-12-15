# Range の cycle・slice_before・slice_after（docs/decisions/2026-12-15-range-cycle-slice.md）
r = (1..4)
p(r.cycle(2) { |v| print v })
p(r.cycle(0) { |v| print v })
p(r.cycle(-3) { |v| print v })
p((3...3).cycle { |v| print v })
puts
p(r.cycle(2).to_a)
p(r.cycle.first(6))
p((1..3).cycle(3).each_slice(4).to_a)
n = 0
x = r.cycle do |v|
  n += v
  break n if n > 13
end
p(x)
p(r.slice_before(3).to_a)
p(r.slice_before((2..3)).to_a)
p(r.slice_before { |v| v.even? }.to_a)
p(r.slice_before { |v| v.odd? }.to_a)
p(r.slice_after(2).to_a)
p(r.slice_after(9).to_a)
p((1...1).slice_after(1).to_a)
p(r.slice_after { |v| print v; v % 3 == 0 }.to_a)
p([5, 1, 2, 6, 3].slice_before { |v| v > 4 }.to_a)
p({ a: 1, b: 2, c: 3 }.slice_after { |k, v| v.even? }.to_a)
