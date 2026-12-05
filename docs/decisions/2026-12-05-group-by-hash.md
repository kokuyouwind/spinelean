# 段階96: Hash の `group_by` と、受け手の配列を書き換えるブロックの `Array#group_by`（2026-12-05）

範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従い、段階95 の「残したもの」から選んだ。凍結した主張は変えていない。
意味論も変えていない。

## 背景

段階95 で、状態を変えるブロックの `group_by`（Array・Range・`include Enumerable`）の一般の仕様を、本体のブロックの1回
`group_blk_step` と結果の形 `GroupAt` で示した。残したのは、Hash の `group_by`（ブロックに渡す組の配列を毎回作る）と、ブロックが
受け手の配列を書き換える Array の `group_by` だった。

## 受け手の配列を書き換えるブロックの `Array#group_by`（`arr_group_by_blk_mut_inv`）

`uniq` の `arr_uniq_blk_mut_inv`（段階90）と同じ形にした。組み込みの `Array#each` は毎回いまの長さと `i` 番目を読み直す
（`each_arr_mut`）。`i` 番目を渡す前（`J i`）に配列の `i` 番目が `xs[i]` で、`J xs.length` のもとで長さが `xs.length` 以下なら、
`group_by` は読んだ要素 `xs` について `GroupAt` を満たす。`W` に元の配列の番地を入れてよい。段階95 の `arr_group_by_blk_inv` は
この系にした（主張は同じ）。`uniq` と違って `group_by` には要素が1つ以下のときの近道がないので、長さの前提は要らない。

## Hash の `group_by`（`hash_group_by_blk_mut_inv`・`hash_group_by_blk_inv`）

Hash の Enumerable の本体は `each` の代わりに `%each_assoc` で、組ごとに新しい配列 `[k, v]` をヒープの末尾に作って渡す。
値の配列の中身は組の配列への参照の列になる。結果は、組の配列の番地の列 `qs`（`PairsAt`。段階91 の `hash_uniq_blk_inv` と同じ）と、
要素の列を `qs.map (.ref "Array")` にした `GroupAt` で述べる。受け手の Hash の組の値を書き換えるブロックも扱う（`each_assoc_mut`）。

組の配列と値の配列はどちらもヒープの末尾に作るので、`group_by` が値の配列を書き換えても組の配列が変わらないことを示す必要がある。
`group_blk_step` は本体が `L` 以降のどの番地を書き換えてもよい形の `P` しか受けないので、組の配列を `P` で追えない。そこで
`group_blk_step_at` を足した: `P` に要るのは Hash の番地 `L` と値の配列の番地 `ps` の書き換えで変わらないことだけで、結論に
値の配列の番地が元のままか新しい番地（ブロックの後のヒープの長さ）を1つ足したものかを加えた。繰り返しの不変条件で
「組の配列の番地はどれも `L` より後ろで、値の配列の番地と違う」を追う。新しい組の配列はいまのヒープの長さ（値の配列はどれも
それより前）、新しい値の配列はブロックの後のヒープの長さ（組の配列はどれもそれより前）なので、どちらも重ならない。
`group_blk_step` は `group_blk_step_at` の系にした（主張は同じ）。

## `arr_tally_eql_call` の整理

段階95 の `tally_step`（`tally` の本体の1回）と `tallyItemE`・`TallyInv`・`tally_hin` を TallyGroupLemmas.lean に移し、段階94 の
`arr_tally_eql_call` の繰り返しの1回をこれで示すようにした（本体のブロックを開く証明の重複を消した。主張は同じ）。

## Specs と差分テスト

`tests/programs/group_mutating.rb`（毎回末尾を取り除くブロック・末尾に足すブロックの `Array#group_by`、キーを集めながら値で集める
`Hash#group_by`、まだ読んでいない組の値を書き換える `Hash#group_by`）で CRuby・Spinel・意味論の出力が一致する。Spinel のバグは
見つからなかった。`Specs/GroupMutating.lean`: `group_pop_half_call`（`xs.group_by { |x| xs.pop; x }`。前から半分の切り上げを
読み、配列には半分の切り捨てが残る。ブロックの1回は `UniqMutating.pop_blk_step`）と `hash_group_seen_call`
（`h.group_by { |k, v| seen << k; v }`。`UniqRangeHash.seen_blk_step`）。

## 残したもの

- Hash の `group_by` で、ブロックが例外を起こす形（`hash_uniq_blk_end` のような `Q` つきの形）
- `include Enumerable` の `each` が組の配列を渡す形の Hash 風クラス（今は組み込みの Hash だけ）
- Hash の `tally` は組の配列がキーになり、意味論の対象外のまま
