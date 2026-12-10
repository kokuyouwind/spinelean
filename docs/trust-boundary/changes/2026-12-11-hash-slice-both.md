# 段階202: Hash の each_slice で読み終えた組とまだ読んでいない組の両方を書き換える仕様

docs/decisions/2026-12-11-hash-slice-both.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`Specs.HashSliceBoth.slice_both_call`** | キーが `0, 1, …, L - 1` で値が整数 `f j` の Hash で、`slice_both(h, k)`（`h.each_slice(k) { \|s\| x = s[0][0]; h[x] = s[-1][1]; h[x + k] = s[0][1] + s[-1][1] if h.key?(x + k) }; h`）は、`0 < k ≤ L`・`L < 2^62`・区切りに入る値 `gv j` が Integer に収まるなら、Hash の値を `finV`（`k` の倍数のキー `x` は `gv(min(x + k, L) - 1)`、ほかは `gv x`）に書き換えてその Hash を返す。`gv` は `k` 以上の `k` の倍数で `gv(j - k) + gv(j - 1)`、ほかは `f j`（`tests/programs/hash_slice_both.rb`） |
| `Specs.HashSliceBoth.gv_of`・`gv_ge`・`first_eq`・`stV_zero`・`stV_fin`・`stV_read`・`stV_mid`・`stV_next`・`assocSliceR_ends` | 仕様の補題（区切りに入る値、途中と最後の Hash の値、区切りの最初と最後の組） |

## 主張の変更

凍結した主張も既存の補題の主張も変えていない。

## 意味論の範囲

意味論は変えていない。テストプログラム `tests/programs/hash_slice_both.rb` を足した（CRuby と意味論が一致。Spinel は既知の差 T10）。

## 信頼する基盤

変更なし。
