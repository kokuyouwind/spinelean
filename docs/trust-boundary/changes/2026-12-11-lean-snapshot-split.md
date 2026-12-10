# lean-snapshot を分けて置く

docs/decisions/2026-12-11-lean-snapshot-split.md

## 主張の変更

変えていない。定理・意味論・Lean のソースには触れていない。

## 信頼する基盤

増えていない。成果物の置き方を変えただけで、lake が内容のハッシュで再ビルドを決める。`make proofs` は全ファイルのソースから調べ直す。
