# 値を2つ渡す Enumerator の any?・all?・none? に利用者のブロックの break を通す

docs/decisions/2026-12-10-two-value-pred-break.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`enumr_pred_twoTXB`** | 値を2つ渡す Enumerator の `any?`・`all?`・`none?` の `ChunkStopsETX` 版で、利用者のブロックが `break`（呼び出し元より外の深さ）で抜けてもよい形。メソッドも同じ `break` で止まり、`B` なら止まったときのヒープは `h` から `W0` だけを書き換えたもの（EnumrTwoPredLemmas.lean） |
| **`Specs.HashEwoAnyBreak.any_break_add_call`** | `r = h.each_with_object(k).any? { \|kv, m\| break nil if kv[1] < 0; kv[1] > m }` のあと `h[k] = 0` を足すメソッドは `anyRaiseVal` を返し、Hash は `k` に 0 を足したものになる（`tests/programs/hash_ewo_any_break.rb`）。`enumr_pred_twoTXB` に `hash_ewo_pack_stopsETX` を重ねる |

## 主張の変更

凍結した主張も既存の補題の主張も変えていない。`enumr_pred_twoTX` は主張を変えずに `enumr_pred_twoTXB` の系にした。

## 意味論の範囲

意味論は変えていない。テストプログラム `tests/programs/hash_ewo_any_break.rb`（CRuby・Spinel・意味論が一致する）を足した。

## 信頼する基盤

変更なし。
