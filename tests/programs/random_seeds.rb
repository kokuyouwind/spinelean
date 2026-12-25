# 同じ種から同じ順に取り出した乱数は同じ値になる。値そのものは CRuby と Spinel で違うので出さない（docs/decisions/2026-12-25-random-input.md）

def draw(r) = [r.rand(100), r.rand, r.rand(3..9), r.rand(1.5..4.25), [1, 2, 3, 4].shuffle(random: r), [5, 6, 7].sample(random: r)]

def error_text
  yield
rescue ArgumentError => e
  e.message
end

p draw(Random.new(42)) == draw(Random.new(42))
p draw(Random.new(42)).size

srand(7)
a = [rand(6), rand, [1, 2, 3].shuffle, rand(2..5)]
srand(7)
b = [rand(6), rand, [1, 2, 3].shuffle, rand(2..5)]
r = Random.new(7)
c = [r.rand(6), r.rand, [1, 2, 3].shuffle(random: r), r.rand(2..5)]
p a == b, b == c
p srand(9), srand(10)

g = Random.new(3)
10.times do
  x = g.rand(6) + 1
  puts "out of range" unless x >= 1 && x <= 6
  f = g.rand * 9007199254740992.0
  puts "not a multiple" unless f == f.floor && f < 9007199254740992.0
  y = g.rand(2.0...3.0)
  puts "out of range" unless y >= 2.0 && y < 3.0
end
p g.seed, g.is_a?(Random)

# 1通りしかない取り出し方は、列を進めない
h = Random.new(3)
h.rand(1)
h.rand(4..4)
[1].shuffle(random: h)
h.bytes(0)
p h.rand(1000) == Random.new(3).rand(1000)

cards = %w[a b c d e]
p cards.sample(3).uniq.size, cards.sample(9).sort == cards, (cards.shuffle - cards).empty?
p error_text { g.rand(0) }, error_text { g.rand(-2) }, error_text { g.rand(5..1) }, rand(5..1), error_text { cards.sample(-1) }
