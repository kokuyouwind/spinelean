# Hash の each_slice の補題の整理と、満ちた区切りが新しいキーを足す仕様（2026-12-10）

## 背景

docs/decisions/2026-12-10-hash-slice-mut.md で、Hash の `each_slice` を「読む組の列を利用者のブロックの不変条件で言う形」
（`hash_each_slice_mut`）にした。そのとき次の候補として2つ残した。

- それまでの `hash_each_slice_stopsETXI_lim`（約 220 行の証明）を `hash_each_slice_mut` の系として証明し直す
- 満ちた区切りのブロックが受け手の Hash に新しいキーを足して RuntimeError になる形の仕様（それまでは組の数が `k` より少ないときに
  RuntimeError になることをテストプログラムで見るだけだった）

## 決めたこと

- `hash_each_slice_mut` のままでは `_lim` を系にできない。`_lim` は `break`・例外で抜けたあとのヒープが `W` だけを書き換えたこと
  （`ChunkStopsETX` の `B`・`X`）を約束するが、`hash_each_slice_mut` の結論は、抜けた状態が「`Q` が成り立つ状態の `each` の数を戻したもの」
  か「`Q` が成り立つ状態そのもの」のどちらかしか言わない。満ちた区切りで抜けた状態は数が1つ多く、最後の区切りで抜けた状態は数が戻っている
  ので、どちらの場合かが分からないと数を言えない。
- そこで、最後の区切りのブロックが抜けたときの性質を別の述語 `Ql` で受ける一般形 `hash_each_slice_mutL` を足し、結論を「`Q` の状態の数を
  戻したもの」と「`Ql` の状態そのもの」に分けた。`hash_each_slice_mut` は `Ql := Q` の系（主張は変えない）。
- `hash_each_slice_mutL` は `_lim` より前（`HashSliceConsWiRevLemmas.lean`）に置き、`_lim` をその系として証明し直した。`J` に「満ちた区切りの
  あいだは `W` か Hash の番地だけを書き換え、数が1つ多い」「最後の区切りのあとは `W` だけを書き換えた」を足し、`Q` に満ちた区切りで抜けた
  ときの性質を、`Ql` に最後の区切りで抜けたときの性質を入れる。`hashIterSet_env` も前へ移した。
- 仕様の例 `tests/programs/hash_slice_full_add.rb` の `slice_full_add(h, k)`。`h.each_slice(k) { |s| h[s[0][0] + k] = s[0][1] }` を
  `rescue RuntimeError` で囲む。キーが `0..L-1` の Hash で、次の区切りの最初のキーが既にあれば値の書き換え（後の区切りが読む。
  `slice_tail` と同じ値の移り変わり）、`L` が `k` で割り切れれば最後の満ちた区切りが書くキー `L` はまだないので RuntimeError、
  割り切れなければ最後の区切りが新しいキーを足す。`Specs.HashSliceFullAdd.slice_full_add_call` は `hash_each_slice_mutL` を
  `Ql := False` で使う（最後の区切りのブロックは抜けない）。

## Spinel との差

Spinel は回す前の値で組を作り（reports/2026-12-10-hash-slice-cons-stale-values.md、束 T10）、回している最中に新しいキーを足しても
RuntimeError にしない（reports/2026-12-01-hash-map-add-key.md、束 T10）。どちらも下書き済み。テストプログラムには前者の
`# spinel-bug:` の注釈をつけた。

## 次の候補

- `hash_each_cons_mut` も最後に抜けたときの性質を分ける必要はない（窓はどれも回している最中に渡る）ので、そのままでよい
- 満ちた区切りのブロックが `break` で抜けたあと受け手に新しいキーを足せる（数が戻っている）ことを、書き換えのある形で言う仕様
- 配列の `each_slice` で、満ちていない最後の区切りのブロックが受け手の配列を伸ばす形の仕様
