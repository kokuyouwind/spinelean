# 段階283: Spinel の Enumerable の Ruby 定義と組み込みの minmax・minmax_by・flat_map の一致

docs/decisions/2026-12-16-enumerable-defs-minmax.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`minmax_eq_builtin`** | 整数の配列で、Spinel の `__enum_minmax(xs)` と組み込みの `Array#minmax` の結果とヒープがちょうど一致する（`Specs/EnumerableDefs.lean`） |
| **`minmax_by_eq_builtin`** | 整数のキーを返す状態を変えないブロックで、`minmax_by` の結果とヒープがちょうど一致する（組み込みは2つずつ組にして比べる） |
| **`flat_map_eq_builtin`** | いまのヒープの配列か `Array` でない値を返す状態を変えないブロックで、`flat_map` の結果とヒープがちょうど一致する |
| **`minmax_call`**・**`minmax_by_call`**・**`flat_map_call`** | Spinel の定義の結果を具体的に書いたもの |
| **`arr_minmax_call`**・**`arr_flat_map_call`**（`ArrMinmaxFlatLemmas.lean`）・**`arr_minmax_by_call`**（`Specs/EnumerableDefs.lean`） | 組み込みの Array のメソッドの結果を具体的に書いたもの |

補題: `mmPick`・`mmPick_fold`・`byPick_pair_min`・`byPick_pair_max`・`byPick_fold_isSome`・`builtinEnumTarget_arrMinmaxBy`
（`Specs/EnumerableDefs.lean`）、`arr_concat_run`・`FlatPiece`・`concat_loop_run`・`lookup_filter_keep`・`builtinEnumTarget_arrFlatMap`・
`builtinEnumTarget_arrMinmax` と `EnumBuiltin "Array" "concat"` のインスタンス（新しい `ArrMinmaxFlatLemmas.lean`）。

## 主張の変更

凍結した定理の主張・既存の補題の主張は変えていない。
