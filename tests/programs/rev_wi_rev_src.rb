# spinel-refuses: Enumerator の with_index に続く reverse_each を Spinel が断る
# 配列の each や Range の each を reverse_each で包んだ Enumerator の with_index(1) を、もう一度 reverse_each で回す
# （docs/decisions/2026-12-08-rev-wi-rev-each.md）。組は前から順に [要素, 後ろから数えた位置] になる。

# 前から x * i（i は後ろから 1 で数えた位置）を足し、i が m を下回ったら IndexError で抜ける
def rev_wi_rev_down(xs, m)
  t = 0
  begin
    xs.each.reverse_each.with_index(1).reverse_each { |x, i| raise IndexError if i < m; t += x * i }
  rescue IndexError
  end
  t
end

# lo..up の要素を前から x * i で足し、x が m を越えたら break で抜ける
def range_rev_wi_rev(lo, up, m)
  t = 0
  (lo..up).each.reverse_each.with_index(1).reverse_each do |x, i|
    break if x > m
    t += x * i
  end
  t
end

p rev_wi_rev_down([3, 1, 4, 1, 5], 0)
p rev_wi_rev_down([3, 1, 4, 1, 5], 3)
p rev_wi_rev_down([3, 1, 4, 1, 5], 6)
p rev_wi_rev_down([], 1)
p rev_wi_rev_down([2, 7], -5)
p rev_wi_rev_down([2, 7], 2)
p range_rev_wi_rev(1, 5, 3)
p range_rev_wi_rev(1, 5, 9)
p range_rev_wi_rev(1, 5, 0)
p range_rev_wi_rev(5, 1, 0)
p range_rev_wi_rev(-2, 2, 1)
