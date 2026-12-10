# 値を1つ渡す Enumerator の any?・all?・none? に利用者のブロックの break を通す

docs/decisions/2026-12-10-one-value-pred-break.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`enumr_pred_TXB`** | 値を1つ渡す Enumerator の `any?`・`all?`・`none?` の `ChunkStopsETX` 版で、利用者のブロックが `break`（呼び出し元より外の深さ）で抜けてもよい形。メソッドも同じ `break` で止まり、`B` なら止まったときのヒープは `h` から `W0` だけを書き換えたもの（EnumrOnePredUniqLemmas.lean） |
| **`Specs.HashSliceAnyBreak.slice_any_break_add_call`** | `r = h.each_slice(n).any? { \|s\| break nil if s[0][1] < 0; s[0][1] > k }` のあと `h[k] = 0` を足すメソッドは `headAnyVal` を返し、Hash は `k` に 0 を足したものになる（`tests/programs/hash_slice_any_break.rb`）。`enumr_pred_TXB` に `hash_slice_enumr_chunkStopsETX` を重ねる |

## 主張の変更

凍結した主張も既存の補題の主張も変えていない。`enumr_pred_TX` は主張を変えずに `enumr_pred_TXB` の系にした。

## 意味論の範囲

意味論は変えていない。テストプログラム `tests/programs/hash_slice_any_break.rb`（CRuby・Spinel・意味論が一致する）を足した。

## 信頼する基盤

変更なし。
