# Hash の each_slice・each_cons の Enumerator の any?・uniq の仕様の例（2026-12-10）

## 背景

値を1つ渡す Enumerator の `any?`・`uniq` の `ChunkStopsETX` 版（`enumr_pred_TX`・`enumr_uniq_TX`、
docs/decisions/2026-12-10-one-value-pred-uniq-tx.md）を足したとき、仕様の例は Hash の `each` の Enumerator だけだった。
`each_slice`・`each_cons` の Enumerator（`hash_slice/cons_enumr_chunkStopsETX`）に重ねる例は、何段階か次の候補に残っていた。

## 決めたこと

意味論も補題も変えていない。仕様の例を `tests/programs/hash_slice_cons_pred_uniq.rb` に2つ足した。どちらも Enumerator のブロックを
例外・`break` で抜けたあと、`h[k] = 0` で新しいキーを足す（Hash の「動いている `each` の数」が戻っていなければ RuntimeError になる）。

- `slice_any_raise_add(h, n, k)`: `h.each_slice(n).any? { |s| raise IndexError if s[0][1] < 0; s[0][1] > k }` を `rescue IndexError` で囲む。
  `enumr_pred_TX` に `hash_slice_enumr_chunkStopsETX` を重ねる（`B`・`X` を真）。値は、区切りの最初の組の値で決まる `headAnyVal`
  （止まる区切りがなければ false、最初に止まる区切りの値が負なら nil、`k` より大きければ true）
- `cons_uniq_break_add(h, n, k)`: `h.each_cons(n).uniq { |w| break nil if w[0][1] < 0; w[0][0] > k }`。
  `enumr_uniq_TX` に `hash_cons_enumr_chunkStopsETX` を重ねる（`B` を真）。値は、窓の最初の組の値に負のものがあれば nil、
  なければ配列で、その長さは窓の最初の組のキーで分けた `uniqByL` の長さ

`any?` は `enumr_pred_TX` が利用者のブロックの `break` を扱わないので例外で、`uniq` は `break` で抜ける形にした
（例外で抜ける `uniq` は `each` の例で済んでいる）。

## Spinel との差

なし（CRuby・Spinel・意味論が一致する）。

## 次の候補

- 内の `each` が受け手の Hash 自身を読んで別の Hash に書く形
- `enumr_pred_TX` に利用者のブロックの `break` を通す形（`enumr_map_stopsE_TX` と同じ）
