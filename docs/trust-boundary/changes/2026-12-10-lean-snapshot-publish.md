# マージ後のスレッドによる lean-snapshot の更新

docs/decisions/2026-12-10-lean-snapshot-publish.md

## 主張の変更

変えていない。定理・意味論・Lean のソースには触れていない。

## 信頼する基盤

増えていない。成果物の使い回しだけで、lake が内容のハッシュで再ビルドを決める。`make proofs` は全ファイルのソースから調べ直す。
