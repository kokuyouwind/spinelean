# lake build の成果物のスナップショット

docs/decisions/2026-12-08-lean-snapshot.md

## 主張の変更

変えていない（凍結した主張も、既存の補題の主張も）。定理・意味論・Lean のソースには触れていない。

## 信頼する基盤

増えていない。スナップショットは `lake build` の成果物の使い回しで、lake が内容のハッシュで再ビルドを決める。
`make proofs`（scripts/AxiomAudit.lean）は成果物ではなく全ファイルのソースから調べ直す。
