# 段階120: String の Range の String の幅の `step` の一般の仕様

docs/decisions/2026-12-06-string-plus-step.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`str_plus_step_inv`** | String の幅 `t` の `(b..e).step(t) { ... }` が最初の `N` 個（`plusStr b t i`）を渡して `N` 番目で止まり、ブロックが不変条件を進めれば、受け手を返して `I N` で終わる（`StringPlusStepLemmas.lean`） |
| **`strPlusNext_desc`**・**`strPlusNext_same`**・**`strPlusNext_asc`**・**`strPlusNext_reach`** | 始まりが終わりより後なら何も渡さない、同じなら端を含むときだけ始まりを1つ、前なら `plusIn`、終わりが `b + t * m` なら `m` 番目まで（端を含まなければ `m - 1` 番目まで） |
| **`plusIn_mono`** | 一度渡さなくなった値のあとは渡さない（幅が空でなければ） |
| `charsCmp_append_left`・`charsCmp_prefix`・`charsCmp_prefix_swap`・`charsCmp_append_of_gt`・`charsCmp_cases`・`charsCmp_plusStr` | 辞書順と前置き |
| `plusStr_toList`・`plusStr_toList_add`・`plusStr_length`・`blockLoop_fun_inv`・`blockSendO_srange_plus`・`sendBlock_srange_plus` | 値と繰り返しと呼び出しの形 |
| **`Specs.StringPlusStepSpec.count_plus_call`**・`count_plus_reach_call`・`count_plus_desc_call` | `n = 0; (a..b).step(t) { \|w\| n += 1 }; n` は止まる番号 `N`。終わりが `a + t * m` なら `m + 1`、始まりが後なら 0 |
| **`Specs.StringPlusStepSpec.total_len_call`**・`total_len_reach_call` | 長さの合計 `lenSum a t N`。終わりが `a + t * m` なら `2 * x = (m + 1) * (2 * a.length + m * t.length)`（Spinel モードでは合計が int64 に収まる前提） |

## 主張の変更

変えていない（凍結した主張も、既存の補題も）。

## 意味論の範囲

変えていない。テストプログラム `string_plus_step_spec.rb` は CRuby と意味論で一致し、Spinel は TypeError（T30。`# spinel-bug:` の印）。

## 信頼する基盤

変えていない。
