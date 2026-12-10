# Hash の each_cons で既にあるキーを書き換えてから break で抜け、そのあと新しいキーを足す仕様（2026-12-10）

## 背景

docs/decisions/2026-12-10-hash-slice-set-break-add.md の `slice_set_break_add_min_call` で、Hash の `each_slice` のブロックが既にある
キーを書き換えてから `break` で抜けても、回し切っても、そのあと新しいキーを足せることを言った。次の候補として「`each_cons` で同じ形」を
残した。同じときに残した「短い配列を伸ばす形」は、`each_cons` には満ちていない窓がなく、要素が `k` 個より少なければブロックが一度も
呼ばれないので、`each_cons` では起きない（配列を伸ばす `each_cons` は docs/decisions/2026-12-10-array-cons-grow.md で済んでいる）。

## 決めたこと

- 仕様の例 `tests/programs/hash_cons_set_break_add.rb` の `cons_set_break_add(h, k, m)`。
  `h.each_cons(k) { |w| break if c >= m; h[w[0][0]] = c; c += 1 }` のあと `h[-1] = c` を実行して `c` を返す。
- キーが `0..L-1` の Hash では `j` 番目の窓の最初のキーは `j` なので、前から `min(m, L + 1 - k)` 個のキーの値がキーと同じ数になり、
  キー `-1` にその数が足される。`hash_each_cons_mut` の `Q`（`break` で抜けたとき）と成功の場合の2通りを、`each_slice` 版と同じく
  `callBlockO` の結果1つ（`hcall`）にそろえ、`h[-1] = c` は1回だけ書いた。
- `j` 番目の窓を渡す前に読む組は `j + k - 1` 番目までで、書き換えたキー（`j` より前）は読み終えているので、読む組の列 `F` は元の
  Hash のままにできる。新しい一般の補題は要らなかった。
- `Specs.HashConsSetBreakAdd.cons_set_break_add_min_call` を一般形にし、`break` で抜ける場合（`m + k ≤ L`）の
  `cons_set_break_add_call` と回し切る場合（`L + 1 ≤ m + k`）の `cons_set_full_add_call` を系にした。

## Spinel との差

CRuby・Spinel・意味論が一致した。

## 次の候補

- 窓の最後のキー（まだ読んでいない組に近いキー）を書き換えて、書き換えた値が後の窓に入る形と、そのあと新しいキーを足す形
- 要素が1つの配列で `pad_last` が終わらないことの仕様（意味論の fuel について「どの fuel でも尽きる」と言う形。前例がない）
