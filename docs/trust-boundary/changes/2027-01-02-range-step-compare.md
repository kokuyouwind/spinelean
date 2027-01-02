# 自作の値の Range#step の比較の回数（2027-01-02）

決定の記録: [2027-01-02-range-step-compare.md](../../decisions/2027-01-02-range-step-compare.md)

## 補題と定理

変更なし。

## 主張の変更

なし。

## 意味論の範囲

変更なし。

## 信頼する基盤

- `harness/library_sources/range_values.rb`: 端が数でない Range の `step` は、繰り返しの最初にも始まりと終わりを比べる（CRuby の `range_step` と同じ）
