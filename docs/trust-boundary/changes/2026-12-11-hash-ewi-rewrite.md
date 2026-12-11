# 引数を省いた with_index と each_with_index の Enumerator で、ブロックが受け手の Hash の値を書き換える形

docs/decisions/2026-12-11-hash-ewi-rewrite.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`with_index_enumr_noarg`** | `e.with_index`（引数なし・ブロックなし）は、`with_index(0)` と同じ状態の Enumerator をヒープの末尾に作る（WithIndexNoArgLemmas） |
| **`Specs.HashEwiRewrite.cycle_ewi_count_call`** | キーが `0…L-1`・値が `g j` の Hash で `cycle_ewi_count(h, K)`（`0 < K ≤ L`）は、窓の最後の組の書き換えたあとの値 `g ((i + (K - 1)) % K)` が番号 `i` より大きい窓の数を返し、Hash は値が `g (j % K)`、動いている `each` の数は 0 に戻る |
| **`Specs.HashEwiRewrite.cycle_wi0_find_index_call`** | 同じ Hash で `cycle_wi0_find_index(h, K)` は、その最初の窓の位置を返し、Hash は `i + 1` 個の窓の書き換えを終えたもの（見つからなければ nil で、Hash は値が `g (j % K)`） |
| **`Specs.HashEwiRewrite.cycle_wi0_find_call`** | 同じ Hash で `cycle_wi0_find(h, K)` は、その最初の窓と番号の組 `[窓, i]`（`wiR`）を返し、Hash は `i + 1` 個の窓の書き換えを終えたもの（見つからなければ nil） |
| **`Specs.HashEwiRewrite.carry_ewi_any_call`** | 同じ Hash で `carry_ewi_any(h, K)`（`0 < K`）は、`sliceLen L K` 個の区切りのどれかで `g 0 < 0 + i` なら true、なければ false |

`#print axioms` はどれも `propext`・`Classical.choice`・`Quot.sound` だけ。

## 主張の変更

なし。凍結した主張も、既存の補題の主張も変えていない。

## 意味論の範囲

意味論は変えていない。テストプログラム `tests/programs/hash_ewi_rewrite.rb` を足した。CRuby と意味論は一致し、Spinel は
回す前の値のまま窓・区切りを作る差（下書き reports/2026-12-10-hash-slice-cons-stale-values.md）で出力が違う。
