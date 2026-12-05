# 段階95: 状態を変えるブロックの `group_by` と、Range・`include Enumerable` の `tally`・`group_by`（2026-12-05）

範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従い、段階94 の「残したもの」から選んだ。凍結した主張は変えていない。
意味論も変えていない。

## 背景

段階94 で組み込みの Array の `tally` と、状態を変えないブロックの Array の `group_by` の一般の仕様を示した。`group_by`・`tally` は
Enumerable の本体（`groupByBodyE`・`tallyBodyE`）が `each` に渡すブロックで作業用の Hash に集めるので、Array・Range・
`include Enumerable` のクラスはどれも同じ本体を通る。違うのは `each` の繰り返しの補題だけ。

## 一般の仕様（`GroupTallyEnumLemmas.lean`）

- 本体のブロックの1回ぶんを一度だけ示す: `group_blk_step`（`group_by`。利用者のブロックはヒープの `W` の番地を書き換え、末尾に
  足してよい）と `tally_step`（`tally`）。繰り返しの1回は `group_iter_step`。`each` の形ごとの定理はこれを `each_arr_inv_of_stops`・
  `each_range_stops'`・`EachYieldsMW` に渡すだけにした（段階91 の `uniq_blk_step` と同じ分け方）
- 状態を変えるブロックはヒープの末尾にオブジェクトを足すので、値の配列の番地は段階94 の `groupHeap` のような決まった並びに
  ならない。結果は値の配列の番地の列 `ps` を引数にした `GroupAt L ps xs ks h` で述べる: 番地 `L` の Hash の組はキー
  `uniqByL keyNorm ks` と `ps` の組（`groupEntriesP`）、`ps` はどれも `L` より後ろで互いに違い、`j` 番目の配列の中身は `groupOf xs ks`
  の `j` 番目のキーの列。`GroupAt.lookup` はキー `y` で引いた結果（値の配列の中身が `y` と `eql?` で同じキーの要素の列か、none）
- `arr_group_by_blk_inv`・`range_group_by_blk_inv`・`enum_group_by_blk_mut_inv`（`enum_group_by_blk_inv` はその系）: 不変条件 `J` は
  ローカル変数、末尾に足すこと、`st.heap.length` 以降の番地の書き換えで変わらないものにする。`uniq` の `J` は作業用の2つの番地だけ
  だったが、`group_by` が書き換える値の配列の番地は前もって決まらないので、`st.heap.length` 以降をまとめて許した。ブロックが
  `group_by` の途中で自分で作ったオブジェクトを `J` で追う形は扱わない
- `range_tally_call`: Integer の Range の値はどれも違うので、どの値も数 1 の組（`tallyEql_of_nodup`）。数え上げの途中の値は 1 だけ
  なので、整数のモードの前提は要らない
- `enum_tally_mw_call`（`enum_tally_call` はその系）: `include Enumerable` のクラスの `tally` は組 `tallyEql xs` の新しい Hash

`Specs/GroupTallyEnum.lean`: `batch_groups_call`（Array）、`range_tally_call`、`range_group_count_call`（Range）、`trio_tally_call`・
`trio_group_count_call`（`include Enumerable`）。ブロックの1回は既存の `UniqStateful.batch_blk_step`・`UniqRangeHash.cnt_blk_step` を使う。

## 差分テスト

`tests/programs/group_tally_enum.rb`（呼んだ回数でキーを決めるブロック、別の配列に足すブロック、Range・Hash・`include Enumerable`、
Float のキーの `tally`）で CRuby・Spinel・意味論の出力が一致する。Spinel のバグは見つからなかった。

## 残したもの

- Hash の `group_by` の一般の仕様（ブロックに渡す組の配列を毎回作るので、値の配列の中身は組の配列の番地の列になる。段階91 の
  `hash_uniq_blk_inv` の `PairsAt` と同じ形で述べられる）
- Hash の `tally` は組の配列がキーになり、意味論の対象外（Hash のキーは Integer・String・Symbol・nil・true・false・Float）
- `arr_tally_eql_call`（段階94）を `tally_step` で示し直すこと（証明の重複の整理。主張は変えない）
- ブロックが受け手の配列を書き換える Array の `group_by`（`arr_uniq_blk_mut_inv` と同じ形）
