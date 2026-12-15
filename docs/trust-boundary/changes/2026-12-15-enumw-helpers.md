# 段階277: Spinel の Enumerator を1つずつ回す helper の実証

docs/decisions/2026-12-15-enumw-helpers.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`each_entry_call`** | 同じ繰り返しの上限で、`__enumw_each_entry` の呼び出しは組み込みの `Array#each` と同じ結果か、どちらも fuel 切れ（どんなブロックでも。tests/programs/enumw_helpers.rb） |
| **`each_entry_eq_each`**・**`each_entry_eq_each_tame`** | 式の段階: 受け手が配列なら、`__enumw_each_entry(e) { … }` が fuel 切れでない結果になる十分大きな fuel で `e.each { … }` と同じ結果 |
| **`map_call`**・**`select_call`**・**`reject_call`** | 状態を変えないブロックで、新しい配列 `ys.map g`・`ys.filter …` をヒープの末尾に置いて返す |
| **`map_eq_builtin`**・**`select_eq_builtin`**・**`reject_eq_builtin`** | そのとき組み込みの `map`・`select`・`reject` と結果が一致する |

補題: `step`・`loop`（helper の中のブロックと組み込みに渡したブロックの1回分・繰り返し全体の対応）、`blockLoop_mono`・
`blockSendO_each_mono`（繰り返しの上限を増やしても fuel 切れでない結果は変わらない）、`map_arr_pure`（組み込みの `Array#map` の
状態を変えないブロックの場合）、`helperMs_ok`（いずれも `Specs/EnumwHelpers.lean`）。

## 主張の変更

凍結した定理の主張・既存の補題の主張は変えていない。

## 意味論の範囲

意味論は変えていない。テストプログラム `tests/programs/enumw_helpers.rb`（CRuby・Spinel・意味論で一致）。

## 信頼する基盤

変わらない。
