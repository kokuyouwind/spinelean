# Array のメソッドの続き（docs/decisions/2026-12-13-array-rest.md）

def evens(xs)
  xs.grep(0..10) { |v| v * 2 }.grep_v(4)
end

def squares(n)
  (0...n).to_a.fill { |i| i * i }
end

def pad(xs, n)
  ys = xs.dup
  ys.fill(0, ys.length, n)
  ys
end

def last_neg(xs)
  xs.rfind { |v| v < 0 }
end

def desc(xs)
  xs.sort { |a, b| b <=> a }
end

xs = [3, -1, 4, -1, 5, 9, 2, 6]
p(evens(xs))
p(squares(5))
p(pad([1, 2], 3))
p(last_neg(xs))
p(desc(xs))
p(xs.one?(9))
p(xs.any?([1, 2]))
p([[1, 2], [3]].any?([1, 2]))
p([1, 2] === [1, 2])
p(xs.fetch_values(0, -1, 2))
ys = [5, 1, 4]
ys.sort! { |a, b| a <=> b }
p(ys)
p([1, 2, 3].fill(7, 1..))
p([1, 2, 3].fill(1) { |i| -i })
p(xs.each_entry { |v| v })
begin
  xs.fetch_values(8)
rescue IndexError => e
  puts e.message
end
