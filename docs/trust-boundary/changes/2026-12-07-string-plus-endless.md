# 段階121: 終わりのない String の Range の String の幅の `step`（`break` で抜ける形）

docs/decisions/2026-12-07-string-plus-endless.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`str_plus_step_inf_breaks`** | 終わりのない `(b..).step(t) { ... }`（`t` は String）で、ブロックが `N` 回目より前は成功して不変条件を進め、`N` 回目までのどこかで `break v` で抜ければ、呼び出しは `v` を返して `Q v` で終わる（`StringPlusEndlessLemmas.lean`） |
| `strPlusNext_endless`・`blockSendO_srange_plus_inf`・`sendBlock_srange_plus_inf` | 終わりがなければ `i` 番目は必ず `plusStr b t i`、呼び出しの形 |
| **`Specs.StringPlusEndlessSpec.first_long_call`**・`first_long_reach_call` | `(a..).step(t) { \|w\| break w if w.length >= n }` は長さがはじめて `n` 以上になる値。`n = \|a\| + m * \|t\|` なら `plusStr a t m` |
| **`Specs.StringPlusEndlessSpec.count_upto_len_call`**・`count_upto_len_reach_call` | 外の変数を数えながら進み、長さが `n` を越えたら `break`。`K` を返す。`n = \|a\| + m * \|t\|` なら `m + 1`（Spinel モードでは int64 に収まる前提） |

## 主張の変更

変えていない（凍結した主張も、既存の補題も）。

## 意味論の範囲

変えていない。テストプログラム `string_plus_endless_spec.rb` は CRuby と意味論で一致し、Spinel は TypeError（T30。`# spinel-bug:` の印）。

## 信頼する基盤

変えていない。
