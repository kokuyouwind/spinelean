# Enumerable・Comparable を include したクラスの継承（2026-12-24）

決定の記録は [docs/decisions/2026-12-24-mixin-inheritance.md](../../decisions/2026-12-24-mixin-inheritance.md)。

## 補題と定理

`lean/SpinelSem/Specs/FinalRound.lean`（`tests/programs/final_round.rb`。公理は `propext`・`Classical.choice`・`Quot.sound` だけ）:

- `find_sum`: `FinalRound` のメソッド表の `sum` は、`Round` が include した Enumerable の `sum` の本体
- `each_yields`: 書き直した `each` は、3つの点を順に1回ずつブロックに渡す
- `sum_call`・`total_run`: 受けついだ `sum` と、それを呼ぶ `total` は、書き直した `each` が渡す3つの点の和。状態は変えない
- `program_output`: ファイル全体の出力

## 主張の変更

なし。`clamp_call`・`between_call`・`enum_max_call` は、`cmpClassE` の定義が変わったので証明の `simp` に `exactClassE` を足した。

## 意味論の範囲

`ClassDef.ok` が認めるクラスを広げた（前に認めていたものはそのまま）。変えた定義: `comparableOk`・`enumerableOk`・`definesSize`・`mixinParentOk`・
`methodsIn`（`inheritMethods`）・`registerCls`・`registerAgain`（`inheritedMixins`）・`cmpClassE`（`exactClassE`）。

## 信頼する基盤

`harness/ast.rb` の、継承と include の組み合わせの読み方と、Enumerable のクラスがあるファイルの `&:sym` の読み方（`enumerable_only?`）を変えた。
`harness/source_rewrite_operators.rb` は、書き換えない場合を足した（`check_comparable`）。`harness/generator_check.rb --kind mixin`（`make check` の
`generator-check`）が CRuby と比べる。
