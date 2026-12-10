# 値を1つ渡す Enumerator の any?・all?・none? に利用者のブロックの break を通す（2026-12-10）

## 背景

値を1つ渡す Enumerator の `any?`・`all?`・`none?` の `ChunkStopsETX` 版 `enumr_pred_TX`
（docs/decisions/2026-12-10-one-value-pred-uniq-tx.md）は、利用者のブロックが値を返すか例外で抜ける場合だけを扱っていた。
利用者のブロックの `break` は扱えず、段階185 の `any?` の例（docs/decisions/2026-12-10-hash-slice-cons-pred-uniq.md）は
例外で抜ける形にしていた。`map`（`enumr_map_stopsE_TX`）は `break` を扱えるので、`any?` などもそろえる。

## 決めたこと

意味論は変えていない。EnumrOnePredUniqLemmas.lean の `enumr_pred_TX` を広げた `enumr_pred_TXB` を足した。

- 利用者のブロック `Y` は、値を返す・例外で抜けるのほかに、`break`（`d` は呼び出し元より外の深さ、`d < st.frames.length`）で抜けてもよい
- そのときメソッドも同じ `break` で止まって `Q` を満たす。`%each_pack` が `break` のあとも書き換えた番地を戻すなら（`B`）、
  止まったときのヒープは `h` から `W0` だけを書き換えたもの
- `any?` などの本体が止まるときに使う内側の `break`（深さ `st.frames.length`）とは深さで分かれる。内側の `break` は
  `callBlockO_brkOut` が値にし、利用者の `break` は `callBlockO_brkOut_ne` がそのまま外に出す

`enumr_pred_TX` は主張を変えず、`enumr_pred_TXB` の系にした（`Q` を「例外で、かつ `Q`」に絞って重ねると `break` で止まる場合は起こらない）。

仕様の例は `tests/programs/hash_slice_any_break.rb` の `slice_any_break_add(h, n, k)`:
`r = h.each_slice(n).any? { |s| break nil if s[0][1] < 0; s[0][1] > k }` のあと `h[k] = 0` を足して `r` を返す。
`enumr_pred_TXB` に `hash_slice_enumr_chunkStopsETX` を重ねる（`B` を真）。値は段階185 の `headAnyVal` と同じ
（例外で抜けたあとの nil と、`break nil` の nil が一致する）。

## Spinel との差

なし（CRuby・Spinel・意味論が一致する）。

## 次の候補

- 内の `each` が受け手の Hash 自身を読んで別の Hash に書く形
- 値を2つ渡す `enumr_pred_twoTX` にも利用者のブロックの `break` を通す形
