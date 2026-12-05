# 段階94: Float のキーの `tally`・`group_by` の一般の仕様（2026-12-05）

範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従い、段階93 の次の候補から選んだ。凍結した主張は変えていない。
意味論も変えていない。

## 背景

段階89 で Hash のキーを `eql?` で比べるようにした（`keyNorm` で -0.0 を 0.0 にそろえる `hashLookup`。NaN どうしを比べる場面は
対象外）。`tally`・`group_by` は作業用の Hash に集めるので、Float の要素やキーでもそのまま CRuby と同じに動く
（`tests/programs/float_hash_keys.rb` の `count_f` で確かめていた）。一般の仕様は Integer の配列の `tally`（段階17 の
`Specs.Tally.tally_call`、Ruby で書いた `tally`）しかなく、組み込みの `Array#tally`・`Array#group_by` の仕様はなかった。

## 一般の仕様（`TallyGroupLemmas.lean`）

- `tallyEql xs`: `eql?` ではじめて出た要素（`uniqByL keyNorm xs`）と、`keyNorm` でそろえて同じ要素の数（`keyCnt`）の組の列。
  CRuby の表に残るキーは先に入れたほう（`[0.0, -0.0].tally` は `{0.0 => 2}`）で、`uniqByL` も先に出たほうを残す
- `arr_tally_eql_call`: 組み込みの Array の `tally`（引数なし）は、組 `tallyEql xs`・既定値 nil の新しい Hash を返す。
  前提は要素がどれも `hashKeyLike`、NaN が多くても1つ、数え上げの途中の値が整数のモードに収まること（Spinel モード）。
  1歩の補題 `tallyEql_snoc`（`h[x] = h.fetch(x, 0) + 1` の後の表）と `tallyEql_fetch`
- `tallyEql_keys_nodup`・`tallyEql_sum`: 表のキーは `eql?` でどれも違い、回数の合計は元の列の長さ
- `arr_group_by_eql_call`: 状態を変えないブロック（値 `q x`）の `group_by` は、ヒープの末尾に新しい Hash を置き、その後ろに
  キーがはじめて出た順に値の配列を置く（`groupHeap`）。`j` 番目のキーの値は番地 `L + 1 + j` の配列で、中身は `eql?` で同じキーの
  要素を元の順に並べた列（`groupOf`）。ブロックは呼び出した時点の積んだ変数（`frames`）さえ同じならどのヒープでも同じ値を返すこと
  を前提にする（`arr_uniq_blk_call` と同じ形）。結果のヒープの形まで決めて述べたのは、値の配列を作る順（はじめてキーが出たとき）と
  番地が、状態を変えないブロックなら決まるから

`Specs/FloatTallyGroup.lean`: `count_f_call`（`xs.tally`）と `group_f_call`（`xs.group_by { |x| x }`）。

## 差分テスト

`tests/programs/float_tally_group.rb`（-0.0・0.0・NaN・Integer と Float の `3` と `3.0`、`x * 0.0` で -0.0 と 0.0 が混ざるキー、
`floor.to_f` のキー）で CRuby・Spinel・意味論の出力が一致する。Spinel のバグは見つからなかった。

## 残したもの

- 状態を変えるブロックの `group_by`（値の配列の番地がブロックの作るオブジェクトと混ざる）。`arr_uniq_blk_eql_inv` と同じく
  不変条件 `J` で述べる形
- Range・Hash・`include Enumerable` の `tally`・`group_by`
- Float の Range（`(0.0..1.0).step(0.5)`、`(1.0..3.0).uniq` の TypeError）は、Range を作るところで意味論の対象外
  （a range whose ends are not both Integer）。ブロックなしの `uniq` の前に Float の Range を意味論に入れる必要がある。
  Float の `step` の ArithmeticSequence（`1.0.step(2.0, 0.5).uniq`）は今の意味論で CRuby と同じに動く
