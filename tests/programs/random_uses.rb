# どの値が出ても同じ結果になる乱数の使い方（docs/decisions/2026-12-25-random-uses.md）
x = rand(2) > 5 ? nil : "s"
p x, rand < 2, rand(1), rand(3..3), rand(10).class, Random.rand(1.5).class, (0...3).include?(rand(3.5))

r = Random.new(42)
p r.rand(100) >= 0, r.rand(100) < 100, r.rand.class, Random.new(5).rand(9) == Random.new(5).rand(9)
v = r.rand(1..6)
p v.between?(1, 6), v > 0

xs = [3, 1, 2, 1]
p xs.shuffle.sort, xs.shuffle(random: Random.new(1)).size, xs.sample(2).size, xs.sample(9).sort, xs.include?(xs.sample), xs.sample.class
p [].sample, [7].sample, [].shuffle, ["a"].shuffle, [].sample(2)
begin
  xs.freeze.shuffle!
rescue FrozenError => e
  puts e.message
end
begin
  xs.sample(-1)
rescue ArgumentError => e
  puts e.message
end
