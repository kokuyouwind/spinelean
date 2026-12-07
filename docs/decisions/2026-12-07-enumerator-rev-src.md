# 一番内側を配列・Range にした reverse_each の重ね（2026-12-07）

範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従い、直前の段の次の候補のうち推奨順の1つめ
「一番内側を配列や Range にした `reverse_each` の重ね」を選んだ。意味論は変えていない。凍結した主張も変えていない。

## 一番内側の Enumerator を種類で分ける

`RevChain`（`EnumrRevDeepLemmas.lean`）は、一番内側を `n.times` の Enumerator に決めていた。段数の帰納法のうち一番内側に
触れるのは `m = 0` の場合だけなので、一番内側の種類 `RevSrc`（`n.times`・Range の `each`・配列の `each`）と、それが渡す値の列
`ys` を引数にした `RevChainS h s ys m d` を足し、同じ組み立てを `ys` について一般にした（`EnumrRevSrcLemmas.lean`）。

- `revChainS_chunkStopsL`: `m` 段の `%each_pack` は `revIter m ys` を順にブロックに渡す。一番内側の場合は既存の
  `times_packStopsW`・`range_packStopsW`・`arr_packStopsW` をそのまま使う
- 配列は Enumerator より前の番地にある（`b < d`）ことを `RevSrc.Holds` に入れた。外の段がヒープを書き換えても、Enumerator の
  番地以下が変わらなければ配列の中身も変わらない（`RevChainS.of_get`）
- `RevChain.toS`: 既存の `RevChain` は `.times` の場合。既存の補題の主張はそのまま残した

## `next` は一番内側が配列でないときだけ

意味論の `%restartable`（`enumrRestartableE`）は、元をたどった受け手が配列なら false を返し、配列の `each` を `reverse_each` で
包んだ Enumerator の `next` を意味論の対象外にする（CRuby の Fiber が途中で止めているあいだに配列が変わると、回し直しと
食い違いうる）。そこで `next` の補題 `revS_next`・`revS_next_end` は前提 `s.Fixed`（`n.times` か Range）をとる。Range の
`%restartable` の補題 `restartable_range` を足した。

## 仕様（`tests/programs/enumerator_rev_src_next_spec.rb`・`Specs/EnumeratorRevSrcNextSpec.lean`）

`(lo..hi).each.reverse_each.reverse_each.reverse_each` を `loop` と `next` で回す。

- `rrev3_count_call`: 最後まで回した回数は Range の長さ `rangeLen lo hi false`
- `rrev3_last_call`・`rrev3_last_pos`: 最後に返った値は、`lo ≤ hi` なら `lo`、そうでなければ nil

配列の `each` を `reverse_each` で2段包んで `each_with_index` で回すメソッド `arev2_wsum` も同じファイルに置いた（全体の出力の
定理で確かめる。メソッドの仕様は書いていない）。CRuby・Spinel・意味論の出力は一致する。

## 対象にしなかったもの

- 配列の重ねを `each_with_index` などで回すメソッドの一般の仕様（`revChainS_chunkStopsL` は呼び出しの時点のヒープの長さを前提にとる
  形なので、それを受け取る `each_with_index` の段の補題が要る）
- ブロックつき with_index の `ChunkStopsW` 版、`n.times` の `%each_pack` の `ChunkStopsE` 版（前の段の残り）
