# ブロックなしの `each_with_index` の Enumerator を `filter_map` で回し、ブロックが例外で抜ける形

docs/decisions/2026-12-08-ewi-filter-map-raise.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`Specs.EwiFilterMapRaise.ewi_big_prod_call`** | `xs.each_with_index.filter_map { \|x, i\| raise IndexError if i >= m; x * i if x > i }` を `rescue IndexError` で囲んだメソッドは、回し切れば添字より大きい要素と添字の積の配列、`m` 個目で抜ければ nil を返し、出力を変えない |
| **`Specs.EwiFilterMapRaise.range_ewi_even_sum_call`** | `(lo..hi).each_with_index.filter_map { \|x, i\| raise IndexError if i >= m; x + i if x % 2 == 0 }` の版 |

## 主張の変更

凍結した主張も既存の補題の主張も変えていない。

## 意味論の範囲

意味論は変えていない。テストプログラム `tests/programs/ewi_filter_map_raise.rb` を足した（CRuby・Spinel・意味論で出力が一致する）。
