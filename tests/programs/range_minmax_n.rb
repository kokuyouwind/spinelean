# Integer の Range の min(n)・max(n)、ブロックつきの min・max、ブロックつきの each_entry。
# docs/decisions/2026-12-13-range-minmax-n.md

# 1 から n までの大きいほうから k 個
def top(n, k)
  (1..n).max(k)
end

# a から b までで、m で割った余りがいちばん大きいもの（同じなら先のもの）
def best_mod(a, b, m)
  (a..b).max { |x, y| (x % m) <=> (y % m) }
end

# a から b までで、t にいちばん近いもの（同じなら先のもの）
def nearest(a, b, t)
  (a..b).min { |x, y| (x - t).abs <=> (y - t).abs }
end

# 1 から n までの和
def total(n)
  s = 0
  (1..n).each_entry { |v| s += v }
  s
end

p top(5, 2)
p((1...4).min(2))
p((3..1).max(2))
p best_mod(1, 10, 4)
p nearest(-5, 5, 3)
p total(4)
p((1..9).each_entry { |v| break v * 10 if v > 2 })
begin
  (1..3).max(-1)
rescue ArgumentError
  puts "ArgumentError"
end
