# Array の cycle・combination・permutation・repeated_combination・repeated_permutation・to_h
# （docs/decisions/2026-12-15-array-cycle-combination.md）

def rounds(xs, n)
  out = []
  xs.cycle(n) { |v| out << v }
  out
end

def first_big(xs, t)
  xs.cycle { |v| break v if v > t }
end

def multisets(xs, k)
  xs.repeated_combination(k).to_a
end

def words(xs, k)
  r = []
  xs.repeated_permutation(k) { |c| r << c.join }
  r
end

def squares(xs)
  xs.to_h { |v| [v, v * v] }
end

p rounds([1, 2, 3], 2)
p rounds([1, 2], 0)
p first_big([1, 5, 2, 9], 4)
p [1, 2, 3].cycle.first(7)
p [1, 2, 3].cycle(2).to_a
grow = [1, 2]
seen = []
grow.cycle(2) { |v| seen << v; grow << 9 if grow.length < 4 }
p seen
p [1, 2, 3].combination(2).to_a
p [1, 2, 3].permutation.to_a
p [1, 2, 3].permutation(2).to_a
p multisets([1, 2, 3], 2)
p multisets([1, 2], 3)
p multisets([1, 2], 0)
p multisets([], 2)
p multisets([1, 2], -1)
p words([1, 2], 2)
p [1, 2].repeated_permutation(1).to_a
p [1, 2, 3].repeated_combination(2) { |c| break c if c.sum > 4 }
p squares([1, 2, 3])
p [[1, 2], [3, 4]].to_h
begin
  [1, 2].to_h { |v| v }
rescue TypeError => e
  puts e.message
end
begin
  [1, 2].to_h { |v| [v] }
rescue ArgumentError => e
  puts e.message
end
