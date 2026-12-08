# ユーザーのクラスの `<=>` を使う Array の `sort`・`min`・`max`（2026-12-08）

## 背景

Spinel のテストで意味論の対象外になるもののうち、ユーザーのクラスのオブジェクトの配列の `sort`・`min`・`max`
（`issue_2961.rb`・`comparable_eq_boxed.rb`・`comparable_no_block_cmp.rb` など）が多かった。
Comparable の演算子・`between?`・`clamp` と、`include Enumerable` したクラスの `min`・`max` はすでにユーザーの `<=>` を呼ぶが、
組み込みの Array のメソッドは要素が Integer・Float・String・Symbol のときしか扱っていなかった。
範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従って決めた。

## 決めたこと

- **対象**: 要素がどれもユーザーのクラスのオブジェクト（`Value.isUserObj`。組み込みのクラスの値と参照でないもの）の空でない配列への、
  ブロックも引数もない `min`・`max`・`sort`。`dispatchO` が `aryObjSendO` に渡し、Enumerable の本体と同じ表（`builtinEnumTable`）の
  `Array#%obj_min`・`Array#%obj_max`・`Array#%obj_sort` を呼ぶ（`aryObjMethods`）。ほかの配列はこれまでどおり `arraySendO`
- **`min`・`max`**: CRuby 4.0.4 の `rb_ary_min` は、先頭がこの種類の値なら `ary_min_generic` で先頭から順に `v <=> いまの最小` を呼び、
  `rb_cmpint` が負なら入れ替える（`max` は正）。Enumerable#min の本体（`enumMinMaxE`）と同じ順なので、その本体を使う。
  `<=>` に出力などの副作用があっても、呼ぶ順まで CRuby と同じ
- **`sort`**: CRuby の `Array#sort` は `ruby_qsort` で並べ、Linux では glibc の `qsort_r`（マージソート）になる。`<=>` を呼ぶ組と順は
  libc で変わる（2・3・5・8 要素で CRuby 4.0.4 の呼ぶ順を記録して確かめた）ので、意味論は手順を写さない。代わりに、
  すべての組の `<=>` を内部の `%obj_cmp` で呼んで表を作り（自分どうしの結果は使わない）、表が厳密な全順序（`cmpOrderOk`: 対角の外が
  ±1 で反対称、「小さい」が推移的）のときだけ、その順に並べる（`%sort_ranked`・`sortRankedO`）。厳密な全順序で並べた列は1つしか
  ないので、正しい比べ方の並べ替えならどの手順でも同じ列になる
- **`sort` の対象外**: CRuby で呼ぶ組と順によって結果が変わるものは意味論の対象外にする。
  - `<=>` が出力かヒープを変えるとき（`pureCmpO` が呼ぶ前後の出力とヒープを比べる。`heapSame`）
  - `<=>` が例外を起こすとき・`break` などで抜けるとき（CRuby ではその組を比べないかもしれない）
  - `<=>` が Integer でない値（nil・Float など）を返すとき。nil なら CRuby は ArgumentError だが、メッセージの相手はどの組を先に比べるかで決まる
  - 0（等しい）があるときと、表が推移的でないとき（CRuby の並べ方は安定でないので、結果が手順で決まる）

## 止まった場所の表示（harness/locate.rb）

`bin/spinelean check`・`run` が止まった場所を探すときに入れる印（`puts` と、呼び出しを包む配列）は出力とヒープを変えるので、
`<=>` の本体に入れると `sort` が対象外になって止まり方が変わる。`<=>` のメソッドの本体には印を入れないことにした
（その中で止まったときは、呼び出しの並びが `<=>` の外までになる）。印は場所を知らせるためだけの道具で、信頼する基盤の外。

## 定理

`UserCmpSortLemmas.lean` の `sortRankedO_spec`: `%sort_ranked` が値を返せば、新しい配列は元の配列の並べ替えで、どの2つも前の要素が
表で小さい（`<=>` が -1）。`dispatch_array_obj` は、上の対象の呼び出しが `Array#%obj_*` に渡ることを示す。

## Spinel との違い

`tests/programs/user_cmp_sort.rb` は CRuby・Spinel・意味論で一致する（`min`・`max` の `<=>` が出力する形も含む）。

## 入れなかったもの

- ブロックつきの `sort`・`min`・`max`、`min(n)`・`max(n)`・`minmax`（Array の `minmax` は `[min, max]` なので、要素がこの種類なら動く）
- ユーザーのクラスのオブジェクトと組み込みの値が混ざった配列（CRuby は先頭の種類で Integer などの速い道から始める。対象外のまま）
- `<=>` が nil のときの ArgumentError（上のとおり）

## 凍結した定理

主張は変えていない。`dispatchO` の配列の場合に `aryObjSendO` を足し、`DenoteProof.lean` の `dispatchO_congr`・`dispatchO_eventually` に
その場合の証明（`aryObjSendO_congr` など）を足した。`HeapLemmas.lean` の `dispatch_array` には、名前が `min`・`max`・`sort`・`%obj_cmp` で
ないことの引数を足した（既定値 `by simp` で、名前を書いた呼び出しはそのまま通る）。
