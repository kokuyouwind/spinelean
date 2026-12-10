# Hash の each_cons(k) のブロックが受け手の既にあるキーの値を書き換えてから break で抜けても、回し切っても、「動いている each の数」は
# 戻るので、そのあと受け手に新しいキーを足せる（docs/decisions/2026-12-10-hash-cons-set-break-add.md）。

# 窓の最初のキーの値を、それまでに数えた窓の数に書き換える。m 個数えたら break で抜け、そのあとキー -1 に数を足す
def cons_set_break_add(h, k, m)
  c = 0
  h.each_cons(k) { |w| break if c >= m; h[w[0][0]] = c; c += 1 }
  h[-1] = c
  c
end

# 途中の窓で抜ける
h = { 0 => 5, 1 => 6, 2 => 7, 3 => 8, 4 => 9 }
p cons_set_break_add(h, 2, 2), h
# 最初の窓で抜ける
e = { 0 => 3, 1 => 4 }
p cons_set_break_add(e, 2, 0), e
# 回し切る（break しない）
f = { 0 => 1, 1 => 2, 2 => 3, 3 => 4 }
p cons_set_break_add(f, 3, 5), f
# ちょうど m 個の窓で回し切る
q = { 0 => 1, 1 => 2, 2 => 3 }
p cons_set_break_add(q, 2, 2), q
# 要素が k 個より少ない: 窓はない
r = { 0 => 6, 1 => 7 }
p cons_set_break_add(r, 3, 4), r
