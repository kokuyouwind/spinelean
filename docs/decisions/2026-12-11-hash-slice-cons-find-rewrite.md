# Hash の each_slice・each_cons の find・find_index のブロックが受け手の Hash の値を書き換える形（2026-12-11）

## 背景

docs/decisions/2026-12-11-hash-slice-cons-pred-rewrite.md は、`ChunkStopsETXSG`（読む組の列を呼ぶ側が決め、不変条件で守らせる約束）と
受け側の `enumr_pred_TXBSG`・`enumr_find_TXBSG`・`enumr_count_TXSG` を足し、次の候補に「`enumr_find_TXBSG` を使う仕様の例」を残した。
`find_index` の受け側 `enumr_find_index_TXB` はまだ `ChunkStopsETX`（ブロックが Hash の値を書き換えない形）でしか言えなかった。

## 決めたこと

意味論は変えていない。

- `enumr_find_index_TXBSG`（EnumrFindIndexBreakLemmas）: `enumr_find_index_TXB` を `ChunkStopsETXSG` に広げた形。ブロックと呼び出しは
  `SR` を保ち、`J`・`T`・`Q` は `TR` を満たす書き換えで崩れず、`J i` が成り立つ状態のヒープで `G i` が成り立つ。元の
  `enumr_find_index_TXB` は同じ主張の系として残した（`enumr_count_TX` から `enumr_count_TXSG` へ広げたときと同じ置き換え）
- `find`・`find_index` は見つけたところで内部の `break` で `each` を抜ける。抜けたあとも Hash の形（`HashShape`。動いている `each` の
  数が戻ること）を言うために、`%each_pack` の約束の `B`（`break` で抜けても `SR` を保つ）を真にして使う。
  `hash_cons_enumr_chunkStopsETXSG`・`hash_slice_enumr_chunkStopsETXSG` は `B` を選べるので、新しい補題は要らなかった

仕様の例 `tests/programs/hash_slice_cons_find_rewrite.rb`（`Specs.HashSliceConsFindRewrite`）:

- `cycle_find(h, k, t)`: `h.each_cons(k).find { |w| x = w[0][0] + k; h[x] = w[0][1] if h.key?(x); w[k - 1][1] > t }`。書き換えは
  `cycle_count` と同じ。最後の組の書き換えたあとの値が `t` より大きい最初の窓を返し、そのときの Hash は `i + 1` 個の窓の書き換えを
  終えたもの（`stageV`）
- `cycle_find_index(h, k, t)`: 同じブロックで `find_index`。位置を返す
- `carry_find(h, k, t)`: `h.each_slice(k).find { |s| x = s[0][0] + k; h[x] = s[0][1] if h.key?(x); s[0][1] > t }`。どの区切りの最初の
  組の値もはじめの組の値になるので、最初の区切りで見つかるか、どこでも見つからないか

## Spinel との差

Spinel は回す前の値のまま窓・区切りを作る（下書き reports/2026-12-10-hash-slice-cons-stale-values.md と同じ差）。
`cycle_find({ 0 => 5, 1 => -7, 2 => 0, 3 => 0, 4 => 0 }, 2, 0)` は CRuby と意味論が `[[1, -7], [2, 5]]`、Spinel が nil。
`carry_find({ 0 => -1, 1 => 3, 2 => 5, 3 => 7, 4 => 2 }, 2, 0)` は CRuby と意味論が nil、Spinel が `[[2, 5], [3, 7]]`。

## 次の候補

- 値を2つ渡す Enumerator（`each_with_index` など）の述語を `ChunkStopsETXSG` に広げる（受け側 `enumr_pred_twoTXBS` などの G 版と、
  値を2つ渡す側の `%each_pack` で読む組を呼ぶ側が決める形）
- `find` で見つけた窓の中身（`assocConsR`）を、組の値まで言い直す補題（今は読む組の列 `F` の位置で言う）
