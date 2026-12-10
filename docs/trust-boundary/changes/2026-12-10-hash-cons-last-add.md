# 段階198: Hash の each_cons で窓の最後のキーを書き換える仕様と、要素1つの配列で pad_last が終わらない仕様

docs/decisions/2026-12-10-hash-cons-last-add.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`Specs.HashConsLastAdd.cons_last_add_call`** | キーが `0, 1, …, L - 1` の Hash で、`cons_last_add(h, k, m)`（`h.each_cons(k) { \|w\| break if c >= m; h[w[-1][0]] = w[0][1]; c += 1 }` のあと `h[-1] = c`）は、`0 < k < 2^62` なら `M = min(m, L + 1 - k)` を返し、前から `M` 個の窓の最後のキー `j + k - 1` の値を書き換える前の `f j` にし（`shV`、後の窓は書き換える前の値を読む）、キー `-1` に `M` を足す（`tests/programs/hash_cons_last_add.rb`） |
| `Specs.HashConsLastAdd.assocConsR_ends`・`shV_set` | 仕様の補題（窓の最初と最後の組、書き換えたあとの値） |
| **`eachSliceO_outOfFuel`**・`sliceLoop_outOfFuel` | 上限より前のどの回でも満ちた区切りがあってブロックが成功すれば、組み込みの `Array#each_slice` は上限で尽きる（`.outOfFuel`） |
| **`Specs.ArraySlicePadLast.pad_last_single_outOfFuel`** | 中身が `[x]` の配列で `2 ≤ k` なら、`pad_last(xs, k)` はどの上限（`c.fuel < 2^62`）でも `.outOfFuel` になる（意味論でも終わらない） |

## 主張の変更

凍結した主張も既存の補題の主張も変えていない。

## 意味論の範囲

意味論は変えていない。テストプログラム `tests/programs/hash_cons_last_add.rb` を足した（CRuby・Spinel・意味論が一致）。

## 信頼する基盤

変更なし。
