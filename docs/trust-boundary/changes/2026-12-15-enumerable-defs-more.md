# 段階282: Spinel の Enumerable の Ruby 定義と組み込みのメソッドの一致の続き

docs/decisions/2026-12-15-enumerable-defs-more.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`filter_map_eq_builtin`**・**`one_eq_builtin`** | 状態を変えないブロックで、Spinel の定義と組み込みの `Array#filter_map`・`one?` の結果がちょうど一致する（`Specs/EnumerableDefs.lean`） |
| **`tally_eq_builtin`** | Hash のキーにできる要素で、Spinel の `__enum_tally(xs)` と組み込みの `Array#tally` の結果がちょうど一致する |
| **`group_by_eq_builtin`** | Hash のキーにできる値を返す状態を変えないブロックで、`group_by` の結果がヒープまでちょうど一致する |
| **`grep_eq_builtin`**・**`grep_v_eq_builtin`**・**`grep_blk_eq_builtin`**・**`grep_v_blk_eq_builtin`** | `pat === x` が状態を変えないとき、`grep`・`grep_v`（ブロックなしとつき）の結果がちょうど一致する |
| **`filter_map_call`**・**`one_call`**・**`tally_call`**・**`group_by_call`**・**`grep_call`**・**`grep_blk_call`**・**`grep_v_call`**・**`grep_v_blk_call`** | Spinel の定義の結果を具体的に書いたもの |
| **`arr_filter_map_call`**・**`arr_one_call`**・**`arr_grep_call`**・**`arr_grep_blk_call`**・**`arr_grep_v_call`**・**`arr_grep_v_blk_call`** | 組み込みの Array のメソッドの結果を具体的に書いたもの（新しい `ArrFilterGrepLemmas.lean`） |

補題: `no_false_nil`・`dec_cast_eq_one`・`set_set_last`（`Specs/EnumerableDefs.lean`）、`arrGet_last`・`countP_take_le_one`・
`builtinEnumTarget_arrFilterMap`・`builtinEnumTarget_arrOne`・`builtinEnumTarget_arrGrep`・`builtinEnumTarget_arrGrepBlk`・
`builtinEnumTarget_arrGrepV`・`builtinEnumTarget_arrGrepVBlk`（`ArrFilterGrepLemmas.lean`）。`filter_take_succ'`・`countP_take_succ` は
`Specs/EnumerableDefs.lean` から `ArrFilterGrepLemmas.lean` へ移した（主張は同じ）。

## 主張の変更

凍結した定理の主張・既存の補題の主張は変えていない（移した2つの補題は名前空間が `SpinelSem` に変わった）。
