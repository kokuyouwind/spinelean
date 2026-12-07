# ブロックなしの each_with_index が作る Enumerator を reverse_each で包み、後ろから組を受けて、見つけたら break で抜ける
# （docs/decisions/2026-12-08-ewi-reverse-each.md）。

# m を超える最後の要素の位置（なければ -1）。後ろから探し、見つけたら break で抜ける
def ewi_last_over(xs, m)
  r = -1
  xs.each_with_index.reverse_each do |x, i|
    if x > m
      r = i
      break
    end
  end
  r
end

p ewi_last_over([3, 1, 4, 1, 5], 3)
p ewi_last_over([3, 1, 4, 1, 5], 4)
p ewi_last_over([3, 1, 4, 1, 5], 5)
p ewi_last_over([], 0)
p ewi_last_over([7, 2], 2)
