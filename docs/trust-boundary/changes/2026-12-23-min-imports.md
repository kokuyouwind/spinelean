# 使っていない import を外す

docs/decisions/2026-12-23-min-imports.md

## 補題と定理

足していない。

## 主張の変更

変えていない。

## 意味論の範囲

変わらない。

## 信頼する基盤

変わらない。変えたのは import の行だけ。`scripts/min_imports.rb` と `scripts/ImportDeps.lean` は手で流す道具で、誤って要る import を外せば
`lake build` が失敗する。
