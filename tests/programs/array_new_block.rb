# ブロックつきの Array.new・引数の Hash に足す tally・変数の Range の %・引数なしの print
# （docs/decisions/2026-12-22-class-values.md）
p Array.new(3) { |i| i * 2 }, Array.new(0) { 1 }, Array.new(2) { [] }
grid = Array.new(2) { |i| Array.new(3) { |j| i * 10 + j } }
grid[0][1] = 99
p grid
n = 4
p Array.new(n) { |i| break i if i == 2; i }
p Array.new(n) { |i| next 9 if i == 2; i }
words = Array.new(2) { +"" }
words[0] << "x"
p words
begin
  Array.new(-1) { 1 }
rescue ArgumentError => e
  puts e.message
end

h = { 1 => 3 }
p [1, 2, 1].tally(h), h
p [1, 2].tally(h).equal?(h), h
p %w[a b a].tally({ "a" => 1 }), (1..3).tally({ 5 => 0 }), { a: 1 }.tally({})
p Set[1, 2].tally({ 2 => 5 })

r = (1..10)
p r % 3, (r % 3).to_a
q = 0.0..1.0
p (q % 0.5).to_a

print
p(print())
