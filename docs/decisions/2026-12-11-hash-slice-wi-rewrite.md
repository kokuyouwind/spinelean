# Hash の each_slice に with_index を重ねた all?・none?・find_index・find で、ブロックが受け手の Hash の値を書き換える形（2026-12-11）

## 背景

docs/decisions/2026-12-11-hash-wi-rewrite.md と 2026-12-11-hash-ewi-rewrite.md は、Hash の `each_slice(k)` に `with_index` を
重ねた Enumerator では `any?` だけを示した（`carry_wi_any`・`carry_ewi_any`）。次の候補に「区切りに `with_index` を重ねた
`find`・`find_index`、`all?`・`none?`」を残した。

## 決めたこと

意味論も補題も変えていない。どれも既にある補題の組み合わせで書けた。

- `%each_pack` は `hash_slice_enumr_chunkStopsETXSG` に `wi_chunkStopsETXSG`（`off = 1`）を重ねたもの（`carry_wi_any` と同じ）
- `all?`・`none?` は値を2つ渡す Enumerator の `enumr_pred_twoTXBSG`（`all?` は `b0 = true`・`stopT = false`、`none?` は
  `b0 = true`・`stopT = true`）。`any?` と同じく Hash の最後の値は言わない
- `find_index` は `enumr_find_index_twoTXBSG`、`find` は組 `[区切り, 番号]` の配列を1つの値として受け取る `enumr_find_TXBSG`
  （値の形は `wiR`、区切りは `assocSliceR`）。どちらも内部の break で抜けるので、`hash_slice_enumr_chunkStopsETXSG` を
  `B := True` にして全体で保つ関係（`HashShape`）を受け取り、動いている `each` の数が 0 に戻ることを言う

仕様の例 `tests/programs/hash_slice_wi_rewrite.rb`（`Specs.HashSliceWiRewrite`）。ブロックはどれも `carry_wi_any` と同じ
`{ |s, i| x = s[0][0] + k; h[x] = s[0][1] if h.key?(x); s[0][1] < i }` で、どの区切りの最初の組の値も、はじめの組の値 `g 0` になる:

- `carry_wi_all(h, k)`: どの区切りでも `g 0 < 1 + i` か（`carAll`）
- `carry_wi_none(h, k)`: どの区切りでも `g 0 < 1 + i` でないか（`carAny` の否定）
- `carry_wi_find_index(h, k)`: `g 0 < 1 + i` の最初の区切りの位置。そのとき Hash は `i + 1` 個の区切りの書き換えを終えたもの（`carryV`）
- `carry_wi_find(h, k)`: 同じ区切りと番号の組 `[区切り, 1 + i]`（`wiR`）

## Spinel との差

Spinel は回す前の値のまま区切りを作る（下書き reports/2026-12-10-hash-slice-cons-stale-values.md と同じ差）。
`carry_wi_all({ 0 => 0, 1 => 3, 2 => 9, 3 => 9, 4 => 9 }, 2)` は CRuby と意味論が true、Spinel が false。
`carry_wi_none({ 0 => 3, 1 => 0, 2 => -9, 3 => 0, 4 => -9, 5 => 0 }, 2)` は CRuby と意味論が true、Spinel が false。
`carry_wi_find_index({ 0 => 5, 1 => 0, 2 => -9, 3 => 0 }, 2)` は CRuby と意味論が nil、Spinel が 1。
`carry_wi_find({ 0 => 3, 1 => 0, 2 => -9 }, 2)` は CRuby と意味論が nil、Spinel が `[[[2, -9]], 2]`。

## 次の候補

- `find` で見つけた窓・区切りの中身（`assocConsR`・`assocSliceR`）を、組の値まで言い直す補題（今は読む組の列 `F` の位置で言う）
- 配列・Range の `each_cons`・`each_slice` に引数を省いた `with_index` を重ねた形（書き換えなし）
