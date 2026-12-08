# ユーザーのクラスの `<=>` を使う Array の sort・min・max

docs/decisions/2026-12-08-user-cmp-sort.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`sortRankedO_spec`** | 比べた結果の表で並べた新しい配列は、元の配列の並べ替えで、どの2つも前の要素が表で小さい（`<=>` が -1）。新しい配列はヒープの末尾に置く（`UserCmpSortLemmas.lean`） |
| `dispatch_array_obj` | 要素がどれもユーザーのクラスのオブジェクトの配列の `min`・`max`・`sort` は `Array#%obj_min` などを呼ぶ（同） |
| `cmpOrderOk_trans`・`idxInsert_perm`・`idxSort_perm`・`cmpChainOk_pairwise`・`map_getD_range` | 上の補題（同） |
| `dispatch_array_cmp`・`objCmpRoute_ints` | ほかの配列の `min`・`max`・`sort` はこれまでどおり `arraySendO`。整数の配列はほかの配列（`HeapLemmas.lean`） |
| `pureCmpO_conv`・`objCmpO_congr`・`objCmpO_eventually`・`aryObjSendO_congr`・`aryObjSendO_eventually` | `dispatchO` に足した場合の fuel の補題（`DenoteProof.lean`） |
| `Specs.UserCmpSort.program_output` | `tests/programs/user_cmp_sort.rb` 全体の出力（生成） |

## 主張の変更

凍結した主張は変えていない。既存の補題では、型クラス `EnumBuiltin` に「配列のブロックなしの呼び出しなら `min`・`max`・`sort`・`%obj_cmp` でない」
という項 `plain` を足し、`EnumBuiltin "Array" "min"`・`"max"`・`"sort"` のインスタンスを消した（この3つは要素の種類で道が変わるので）。
`dispatch_array` の主張は同じで、前提の型クラスが強くなった。これを使っていた `Specs/FoldStats.lean` の `min`・`max`・`sort` は
`dispatch_array_cmp` に書き換えた。

## 意味論の範囲

- 要素がどれもユーザーのクラスのオブジェクトの配列の `min`・`max`（CRuby と同じ順で `<=>` を呼ぶ。これまでは対象外）
- 同じ配列の `sort`（すべての組の `<=>` が副作用なしに -1・1 を返し、厳密な全順序のときだけ。ほかは対象外のまま）
- テストプログラム `tests/programs/user_cmp_sort.rb`（CRuby・Spinel・意味論で一致）
