# spinel-refuses: Enumerator の with_index に続く reverse_each を Spinel が断る
# ブロックなしの Hash#each の with_index(1) が作る Enumerator を reverse_each で包み、後ろから組と位置を受けて、
# 値が m を超える組を見つけたら break で抜ける（docs/decisions/2026-12-08-hash-tmp-write.md）。

# 値が m を超える最後の組の位置（1 から数える。なければ 0）
def hash_wi_last_over(h, m)
  r = 0
  h.each.with_index(1).reverse_each do |kv, i|
    if kv[1] > m
      r = i
      break
    end
  end
  r
end

p hash_wi_last_over({ 1 => 3, 2 => 1, 3 => 4, 4 => 1, 5 => 5 }, 3)
p hash_wi_last_over({ 1 => 3, 2 => 1, 3 => 4, 4 => 1, 5 => 5 }, 4)
p hash_wi_last_over({ 1 => 3, 2 => 1, 3 => 4, 4 => 1, 5 => 5 }, 5)
p hash_wi_last_over({}, 0)
p hash_wi_last_over({ 10 => 7, 20 => 2 }, 2)
