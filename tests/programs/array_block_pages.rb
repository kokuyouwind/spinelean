# Array のブロックをとるメソッドの続き（map!・select!・reject!・delete_if・keep_if・each_index・sort_by!・rindex・uniq!・
# min・max・bsearch・combination・permutation）。docs/decisions/2026-12-12-array-block-methods.md

# 点数を2倍して1足す（その場で書き換える）
def bump(scores)
  scores.map! { |x| x * 2 + 1 }
end

# 偶数だけを残す。何も除かなければ nil
def keep_even(xs)
  xs.select! { |x| x.even? }
end

# 合計が t 以下になる組の数
def pairs_within(xs, t)
  n = 0
  xs.combination(2) { |c| n += 1 if c[0] + c[1] <= t }
  n
end

a = [3, 1, 4, 1, 5]
p bump(a), a
b = [2, 4, 6]
p keep_even(b), keep_even([1, 2, 3, 4])
c = [5, 2, 8, 1, 9]
p c.reject! { |x| x > 6 }, c
p c.delete_if { |x| x == 2 }, c.keep_if { |x| x < 5 }
d = [10, 20, 30]
d.each_index { |i| print i, ":", d[i], " " }
puts
e = [3, 1, 2]
p e.sort_by! { |x| -x }, e
p [1, 2, 3, 2, 1].rindex { |x| x == 2 }
f = [1, 2, 3, 4, 5]
p f.uniq! { |x| x % 3 }, f
p [4, 7, 2].min { |x, y| x <=> y }, [4, 7, 2].max { |x, y| (x % 4) <=> (y % 4) }
p [1, 3, 5, 7, 9].bsearch { |x| x >= 4 }, [1, 3, 5, 7, 9].bsearch_index { |x| 7 <=> x }
p pairs_within([1, 2, 3, 4], 5)
g = [1, 2, 3, 4, 5]
p g.select! { |x| break 0 if x == 4; x.odd? }, g
[1, 2, 3].permutation(2) { |q| print q.join, " " }
puts
