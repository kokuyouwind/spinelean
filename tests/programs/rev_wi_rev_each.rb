# spinel-refuses: Enumerator の with_index に続く reverse_each を Spinel が断る
# 配列の each の with_index(1) が作る Enumerator を reverse_each で包み、後ろから組を受けて、添字が下限を下回ったら例外で抜ける
# （docs/decisions/2026-12-08-wi-reverse-each.md）。

# 後ろから x * i を足し、添字 i が m を下回ったら IndexError で抜ける
def wi_rev_down(xs, m)
  t = 0
  begin
    xs.each.with_index(1).reverse_each { |x, i| raise IndexError if i < m; t += x * i }
  rescue IndexError
  end
  t
end

p wi_rev_down([3, 1, 4, 1, 5], 0)
p wi_rev_down([3, 1, 4, 1, 5], 3)
p wi_rev_down([3, 1, 4, 1, 5], 6)
p wi_rev_down([], 1)
p wi_rev_down([2, 7], -5)
p wi_rev_down([2, 7], 2)
