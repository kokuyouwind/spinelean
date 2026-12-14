# Comparable の残り（clamp(Range)・ユーザーの <=> を使う sort!・min(n)・max(n)・sort_by）

docs/decisions/2026-12-14-comparable-rest.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`evalSend_int_clamp_range`** | `n.clamp(lo..hi)`（lo ≤ hi）は `max lo (min n hi)` |
| `evalSend_int_clamp_excl` | `n.clamp(lo...hi)` は ArgumentError |
| `dispatch_array_obj_sort_bang`・`dispatch_array_obj_minmax_n`・`dispatch_array_obj_sort_by` | 要素（`sort_by` はキー）がどれもユーザーのクラスのオブジェクトなら `Array#%obj_sort!`・`Array#%obj_min_n`・`Array#%obj_max_n`・`Array#%obj_sort_by` を呼ぶ |

## 主張の変更

凍結した主張は変えていない。補題 `dispatch_array_cmp`（HeapLemmas.lean）に、引数なしの呼び出しであること `vs = []` を既定値 `by rfl` の
引数で足した（`min(n)` などが別の道を通るようになったため。使っている所は引数なしなので書き換えは要らない）。
`EnumBuiltin.plain` の除く名前に `sort!`・`%sort_by` を足した。

## 意味論の範囲

Integer・Float・String の `clamp(range)`（`clampRangeE`・`strClampE`）。ユーザーのクラスのオブジェクトの配列の `sort!`・`min(n)`・`max(n)`、
キーがユーザーのクラスのオブジェクトの `sort_by`・`sort_by!`（`objRouteName`・`aryObjMethods`）。
Range でない引数1つの `clamp`、`<=>` が副作用のある・厳密な全順序でない比べ方は意味論の対象外。テストプログラム tests/programs/comparable_rest.rb。

## 信頼する基盤

変えていない。
