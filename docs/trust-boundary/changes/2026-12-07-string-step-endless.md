# 段階122: 終わりのない String の Range の整数の幅の `step`（`break` で抜ける形）

docs/decisions/2026-12-07-string-step-endless.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| `StrWalk.pre`・`walkEveryLoop_stops` | 先頭の並び `ss` から `k` 個ごとに取った並びの最後の要素までにブロックが失敗すれば、`walkEveryLoop` はその失敗で止まる（`StringStepEndlessLemmas.lean`） |
| **`str_step_breaks`**・`strStepO_breaks`・`pickEvery_range` | String の Range の整数の幅 `k` の `step` で、先頭の `N * k + 1` 個が `f 0, f 1, ...` なら、ブロックが `N` 回目までのどこかで `break v` で抜ければ呼び出しは `v` を返す。`i` 回目に渡すのは `f (i * k)` |
| `num_pre`・`succ_pre`・`strWalkInit_num_endless`・`strWalkInit_succ_endless` | 終わりのない String の Range の並び（数字だけなら `padNum w (b + i)`、ほかは `succ` を重ねた値） |
| **`num_step_inf_breaks`**・**`succ_step_inf_breaks`**・`sendBlock_srange_step_inf` | 終わりのない `(b..).step(k) { ... }` の `break` で抜ける形と呼び出しの形 |
| **`Specs.StringStepEndlessSpec.nth_step_walk_call`**・`nth_step_num_call`・`nth_step_succ_call` | `(a..).step(k)` の `m` 番目 `f (m * k)` を返す（Spinel モードでは `m` が int64 に収まる前提） |
| **`Specs.StringStepEndlessSpec.join_first_walk_call`**・`join_first_num_call` | `k` 個ごとに取った最初の `m` 個をつないだ文字列を返す |

## 主張の変更

変えていない（凍結した主張も、既存の補題も）。

## 意味論の範囲

変えていない。テストプログラム `string_step_endless_spec.rb` は CRuby・Spinel・意味論で一致する。

## 信頼する基盤

変えていない。
