# 値を1つ渡す Enumerator の map を、回しているあいだだけ書き換える番地が戻る形に広げる（2026-12-09）

## 背景

docs/decisions/2026-12-09-tmp-write-exc-restore.md で、`%each_pack` が回しているあいだだけ番地 `T`（Hash の「動いている `each` の数」）を
書き換え、利用者のブロックが `break`・例外で抜けたあとも戻す約束（`ChunkStopsETX B X`）を、値を2つ渡す Enumerator の `map`・`select`・
`count`・`uniq` と `any?` に通した。Hash の `each_slice(n)`・`each_cons(n)` の Enumerator の `%each_pack` もこの約束を満たす
（`hash_slice_enumr_chunkStopsETX`・`hash_cons_enumr_chunkStopsETX`）が、この Enumerator は値（区切り・窓の配列）を1つそのまま渡すので
（`ValsOther`）、`map` の一般の仕様は `ChunkStopsE` だけを受ける `enumr_map_stopsE` しかなく、仕様の例が書けなかった。
`select` の一般の仕様 `enumr_select_stopsETX` は値を分けないので、もともと1つ渡す Enumerator にも使える。

## 決めたこと

- `enumr_map_stopsE_TX`（`MapExcLemmas.lean`）: `enumr_map_stopsE_twoTX` の、値を分けずに渡す Enumerator（`ValsOther`）の形。
  前提と結論は `enumr_map_stopsE_twoTX` から `hR2`（値が2要素の配列）と `hsplit`（ブロックが分けた値とまとめた値を同じに受ける）を
  除いたもの
- `enumr_map_stopsE` は、`T` が空で利用者のブロックが `break` で抜けない場合として `enumr_map_stopsE_TX` から導く系にした
  （主張は変えず、証明だけを差し替えた。証明の重複が1つ減る）
- 仕様の例（`tests/programs/hash_slice_map_restore.rb`・`Specs/HashSliceMapRestore.lean`）:
  - `slice_map_raise_add_call`: `h.each_slice(n).map { |s| raise IndexError if s[0][1] > k; s[0][1] }` を `rescue` で囲み、そのあと
    `h[k] = 0`。区切りの最初の組の値に `k` より大きいものがあれば nil、なければ区切りの最初の組の値の配列（`headVals`）
  - `cons_map_break_add_call`: `h.each_cons(n).map { |w| break nil if w[0][1] > k; w[0][0] }` のあと `h[k] = 0`。窓の最初の組の値に
    `k` より大きいものがあれば nil、なければ窓の最初の組のキーの配列
  - どちらも Hash は `k` に 0 を足したもの（`hashInsert`）になり、RuntimeError にならない。組の列 `es` は任意で、キー・値が整数で
    あることだけを前提にする

## Spinel との差

なし（CRuby・Spinel・意味論が一致する）。
