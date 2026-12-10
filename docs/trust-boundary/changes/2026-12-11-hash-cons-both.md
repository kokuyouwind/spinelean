# 段階201: Hash の each_cons で読み終えた組とまだ読んでいない組の両方を書き換える仕様

docs/decisions/2026-12-11-hash-cons-both.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`Specs.HashConsBoth.cons_both_call`** | キーが `0, 1, …, L - 1` で値が整数 `f j` の Hash で、`cons_both(h, k)`（`h.each_cons(k) { \|w\| x = w[-1][0]; h[w[0][0]] = w[-1][1]; h[x + 1] = w[0][1] + w[-1][1] if h.key?(x + 1) }; h`）は、`0 < k < 2^62`・`L < 2^62`・窓に入る値 `gv j` が Integer に収まるなら、Hash の値を `finV`（`j + k ≤ L` なら `gv(j + k - 1)`、ほかは `gv(j)`）に書き換えてその Hash を返す。`gv` ははじめの `k` 個が `f j`、その先が `gv(j - k) + gv(j - 1)`（`tests/programs/hash_cons_both.rb`） |
| `Specs.HashConsBoth.gv_lt`・`gv_ge`・`stV_zero`・`stV_fin`・`ne_of_arrGet_hashGet` | 仕様の補題（窓に入る値、途中と最後の Hash の値、配列と Hash の番地が別） |

## 主張の変更

凍結した主張も既存の補題の主張も変えていない。

## 意味論の範囲

意味論は変えていない。テストプログラム `tests/programs/hash_cons_both.rb` を足した（CRuby と意味論が一致。Spinel は既知の差 T10）。

## 信頼する基盤

変更なし。
