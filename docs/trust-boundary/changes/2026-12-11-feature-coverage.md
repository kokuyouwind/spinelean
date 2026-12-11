# 文法要素・メソッドごとの対応状況の一覧

docs/decisions/2026-12-11-feature-coverage.md

## 主張の変更

変えていない（定理・意味論・harness/ast.rb は変えていない）。

## 意味論の範囲

変えていない。`harness/feature_coverage.rb` と `tests/feature_probes/` は、意味論が CRuby と同じ結果を出す文法要素・メソッドを数えるだけで、
差分テストにも make check にも入れない。結果は `docs/coverage/features.md`。
