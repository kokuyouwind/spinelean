# Hash の each_slice(k) のブロックが受け手の既にあるキーの値を書き換えてから break で抜けても、「動いている each の数」は戻る。
# 満ちた区切りで抜けたときも、満ちていない最後の区切りで抜けたときも、そのあと受け手に新しいキーを足せる
# （docs/decisions/2026-12-10-hash-slice-set-break-add.md）。

# 区切りの最初のキーの値を、それまでに数えた区切りの数に書き換える。m 個数えたら break で抜け、そのあとキー -1 に数を足す
def slice_set_break_add(h, k, m)
  c = 0
  h.each_slice(k) { |s| break if c >= m; h[s[0][0]] = c; c += 1 }
  h[-1] = c
  c
end

# 満ちた区切りで抜ける
h = { 0 => 5, 1 => 6, 2 => 7, 3 => 8, 4 => 9 }
p slice_set_break_add(h, 2, 1), h
# 満ちていない最後の区切りで抜ける
g = { 0 => 5, 1 => 6, 2 => 7, 3 => 8, 4 => 9 }
p slice_set_break_add(g, 2, 2), g
# 最初の区切りで抜ける
e = { 0 => 3, 1 => 4 }
p slice_set_break_add(e, 3, 0), e
# 回し切る（break しない）
f = { 0 => 1, 1 => 2, 2 => 3 }
p slice_set_break_add(f, 2, 5), f
# 組の数が k で割り切れ、ちょうど m 個の区切りで回し切る
q = { 0 => 1, 1 => 2, 2 => 3, 3 => 4 }
p slice_set_break_add(q, 2, 2), q
# 要素が k 個より少ない: 区切りは1つで、回し切る
r = { 0 => 6, 1 => 7 }
p slice_set_break_add(r, 3, 4), r
