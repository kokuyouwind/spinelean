# spinel-refuses: Enumerator の with_index に続く reverse_each を Spinel が断る
# Range の each や n.times の with_index(1) が作る Enumerator を reverse_each で包み、後ろから組を受けて、下限を下回ったら
# break で抜ける（docs/decisions/2026-12-08-range-wi-reverse-each.md）。

# lo..up の要素を後ろから x * i（i は 1 から数えた位置）で足し、x が m を下回ったら break で抜ける
def range_wi_rev(lo, up, m)
  t = 0
  (lo..up).each.with_index(1).reverse_each do |x, i|
    break if x < m
    t += x * i
  end
  t
end

# 0...n を後ろから x + i で足し、x が m を下回ったら break で抜ける
def times_wi_rev(n, m)
  t = 0
  n.times.with_index(1).reverse_each do |x, i|
    break if x < m
    t += x + i
  end
  t
end

p range_wi_rev(1, 5, 3)
p range_wi_rev(1, 5, 0)
p range_wi_rev(1, 5, 6)
p range_wi_rev(5, 1, 0)
p range_wi_rev(-2, 2, -1)
p times_wi_rev(5, 2)
p times_wi_rev(5, 0)
p times_wi_rev(0, 0)
p times_wi_rev(3, 9)
