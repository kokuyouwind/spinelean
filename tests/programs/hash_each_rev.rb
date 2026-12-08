# ブロックなしの Hash#each が作る Enumerator を reverse_each で包み、後ろから組を受けて、見つけたら break で抜ける
# （docs/decisions/2026-12-08-hash-tmp-write.md）。

# 値が m を超える最後の組のキー（なければ -1）。後ろから探し、見つけたら break で抜ける
def hash_last_over(h, m)
  r = -1
  h.each.reverse_each do |k, v|
    if v > m
      r = k
      break
    end
  end
  r
end

p hash_last_over({ 1 => 3, 2 => 1, 3 => 4, 4 => 1, 5 => 5 }, 3)
p hash_last_over({ 1 => 3, 2 => 1, 3 => 4, 4 => 1, 5 => 5 }, 4)
p hash_last_over({ 1 => 3, 2 => 1, 3 => 4, 4 => 1, 5 => 5 }, 5)
p hash_last_over({}, 0)
p hash_last_over({ 10 => 7, 20 => 2 }, 2)
