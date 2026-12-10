# 段階195: Hash の each_slice で既にあるキーを書き換えてから break で抜け、そのあと新しいキーを足す仕様

docs/decisions/2026-12-10-hash-slice-set-break-add.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`Specs.HashSliceSetBreakAdd.slice_set_break_add_call`** | キーが `0, 1, …, L - 1` の Hash で、`slice_set_break_add(h, k, m)`（`h.each_slice(k) { \|s\| break if c >= m; h[s[0][0]] = c; c += 1 }` のあと `h[-1] = c`）は、`0 < k < 2^62`・`m * k < L` なら `m` を返し、前から `m` 個の区切りの最初のキー `j * k` の値を `j` にし（`cntV`）、キー `-1` に `m` を足す。満ちた区切りで抜けても最後の区切りで抜けても `each` の数は 0 に戻る（`tests/programs/hash_slice_set_break_add.rb`） |
| `Specs.HashSliceSetBreakAdd.cntV_set`・`keyed_lookup_neg` | 仕様の補題（区切りの最初のキーの書き換え、負のキーは `keyed` にない） |

## 主張の変更

凍結した主張も既存の補題の主張も変えていない。

## 意味論の範囲

意味論は変えていない。テストプログラム `tests/programs/hash_slice_set_break_add.rb` を足した（CRuby・Spinel・意味論が一致）。

## 信頼する基盤

変更なし。
