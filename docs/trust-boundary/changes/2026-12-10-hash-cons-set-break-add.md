# 段階197: Hash の each_cons で既にあるキーを書き換えてから break で抜け、そのあと新しいキーを足す仕様

docs/decisions/2026-12-10-hash-cons-set-break-add.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`Specs.HashConsSetBreakAdd.cons_set_break_add_min_call`** | キーが `0, 1, …, L - 1` の Hash で、`cons_set_break_add(h, k, m)`（`h.each_cons(k) { \|w\| break if c >= m; h[w[0][0]] = c; c += 1 }` のあと `h[-1] = c`）は、`0 < k < 2^62` なら `M = min(m, L + 1 - k)` を返し、前から `M` 個のキー `j` の値を `j` にし（`idxV`）、キー `-1` に `M` を足す。`break` で抜けても回し切っても `each` の数は 0 に戻る（`tests/programs/hash_cons_set_break_add.rb`） |
| `Specs.HashConsSetBreakAdd.cons_set_break_add_call`・`cons_set_full_add_call` | 上の系（`m + k ≤ L` で `break`、`L + 1 ≤ m + k` で回し切る） |
| `Specs.HashConsSetBreakAdd.idxV_set` | 仕様の補題（前から `j` 個のキーの書き換え） |

## 主張の変更

凍結した主張も既存の補題の主張も変えていない。

## 意味論の範囲

意味論は変えていない。テストプログラム `tests/programs/hash_cons_set_break_add.rb` を足した（CRuby・Spinel・意味論が一致）。

## 信頼する基盤

変更なし。
