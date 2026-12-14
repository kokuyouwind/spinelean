# 外のリポジトリで Ruby に Lean の証明をつける使い方

docs/decisions/2026-12-14-external-project.md

## 補題と定理

Lean の定理は足していない（bin/spinelean と harness の変更だけ）。外のリポジトリの定理は、spinelean-examples の
`Proofs/Specs/Clamp.lean`（`clamp_call`・`clamp_in_range`）のように、外のリポジトリの側にある。

## 主張の変更

変えていない（`lean/` のファイルは触っていない）。

## 意味論の範囲

変えていない。

## 信頼する基盤

増えていない。プロジェクトのモードの bin/spinelean（init・gen・audit・verify）は証明の外の道具で、定理の正しさは Lean が確かめる。
Ruby → 意味論の AST（Prism・harness/ast.rb）が信頼する基盤であることも変わらない。`audit` は外のリポジトリの定理の公理を調べる
（spinelean 自身は `make check` の `proofs`）。
