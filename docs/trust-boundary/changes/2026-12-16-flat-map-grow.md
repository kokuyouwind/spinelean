# 段階284: ヒープを伸ばすブロックの flat_map と、文字列の配列の minmax

docs/decisions/2026-12-16-flat-map-grow.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`flat_map_grow_eq_builtin`** | ブロックがヒープの後ろに `ext x` を足して値を返す（`FlatPieceAt`）とき、Spinel の `__enum_flat_map(xs)` と組み込みの `Array#flat_map` の結果とヒープがちょうど一致する（`Specs/EnumerableDefs.lean`） |
| **`minmax_strs_eq_builtin`** | 空でない文字列の配列で、`__enum_minmax(xs)` と組み込みの `Array#minmax` の結果とヒープがちょうど一致する |
| **`flat_map_grow_call`**・**`minmax_strs_call`** | Spinel の定義の結果を具体的に書いたもの |
| **`arr_flat_map_grow_call`**・**`arr_minmax_strs_call`**（`ArrMinmaxFlatLemmas.lean`） | 組み込みの Array のメソッドの結果を具体的に書いたもの |

補題: `heap_set_mid`・`cons_eq_mid`・`arrGet_ext`・`FlatPieceAt`・`flat_pure_grow`（`ArrMinmaxFlatLemmas.lean`）、
`mmPickS`・`mmPickS_fold`（`Specs/EnumerableDefs.lean`）。

## 主張の変更

凍結した定理の主張・既存の補題の主張は変えていない。段階283 の `flat_map_call`・`arr_flat_map_call` は、主張を変えずに
証明を `flat_map_grow_call`・`arr_flat_map_grow_call` の系に置き換えた（新しい定理が前の主張を系として含む一般化）。

