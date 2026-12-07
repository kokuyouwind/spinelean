# ブロックなしの Range の `each_with_index` の Enumerator を `next` で回す仕様の例

docs/decisions/2026-12-08-range-ewi-next.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`Specs.RangeEwiNext.range_isum_call`** | `(a..b).each_with_index` の Enumerator を `loop` と `next` で最後まで回して `pair[0] * pair[1]` を足すメソッドは、どんな Integer `a`・`b` でも `rpart a L`（`a * 0 + (a + 1) * 1 + ...`、`L` は Range の長さ）を返し、出力を変えない（`tests/programs/range_ewi_next.rb`） |

## 主張の変更

凍結した主張も既存の補題の主張も変えていない。

## 意味論の範囲

意味論は変えていない。テストプログラム `tests/programs/range_ewi_next.rb` を足した（CRuby・Spinel・意味論の出力が一致する）。

## 信頼する基盤

変えていない。
