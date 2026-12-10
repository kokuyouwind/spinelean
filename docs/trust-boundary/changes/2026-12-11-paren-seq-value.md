# 括弧の中の文の並びの値と、slice_both の組が k より少ない場合

docs/decisions/2026-12-11-paren-seq-value.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`Specs.HashSliceBoth.slice_both_call_all`** | `slice_both(h, K)` の仕様を `0 < K`・`K < 2^62` に広げた（`K ≤ L` を外した）。`0 < L < K` では `each_slice` の幅が `L` になる |
| `Specs.HashSliceBoth.slice_both_call` | もとの主張（`K ≤ L`）。`slice_both_call_all` の系 |
| `Specs.HashSliceBoth.slice_both_call_short` | `L < K` なら、最初のキー `0` が最後の値 `f (L - 1)` になり、ほかは変わらない |
| **`Specs.ParenSeqValue.sq_next_call`** | `x = (y = n + 1; y * y)` の `sq_next(n)` は `(n + 1) * (n + 1)` を返す（`-2^31 ≤ n < 2^31`） |
| **`Specs.ParenSeqValue.tri2_call`** | `r = (s = 0; i = 0; while ...; s * 2)` の `tri2(n)` は `n * (n + 1)` を返す（`n < 2^31`） |
| **`Specs.ParenSeqValue.pick_call`** | 三項演算子の両方の枝が括弧の中の並びの `pick(n)` は `2 < n` なら `11 * n`、ほかは `-2 * n` を返す |
| `Specs.ParenSeqValue.sq_le`・`tsum`・`tsum_two`・`tri_cond`・`tri_step`・`neg_run'` | 仕様の補題 |

## 主張の変更

`slice_both_call` は前提を外して強めた `slice_both_call_all` を足し、もとの主張は系として残した（主張は変えていない）。
凍結した主張も、ほかの補題の主張も変えていない。

## 意味論の範囲

意味論は変えていない。テストプログラム `tests/programs/paren_seq_value.rb` を足し、`tests/programs/hash_slice_both.rb` に
組が `k` より少ない例を足した（CRuby と意味論が一致。Spinel は hash_slice_both.rb で既知の不一致のまま）。

## 信頼する基盤

変更なし。
