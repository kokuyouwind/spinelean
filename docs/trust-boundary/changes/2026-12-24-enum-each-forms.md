# Enumerable のクラスの `each` の引数と、値を2つ以上渡す `yield`（2026-12-24）

決定の記録は [docs/decisions/2026-12-24-enum-each-forms.md](../../decisions/2026-12-24-enum-each-forms.md)。

## 補題と定理

`lean/SpinelSem/Specs/DigitMirror.lean`（`tests/programs/digit_mirror.rb`。公理は `propext`・`Classical.choice`・`Quot.sound` だけ）:

- `each_run`: `yield @a, @b; yield @b, @a` の `each` は、どんなブロックにも、新しい配列 `[a, b]`・`[b, a]` をこの順に1回ずつ渡す
- `mirrored_call`: `a`・`b` が 0 から 9 なら、`mirrored(a, b)` は `11 * (a + b)`。もとからあった配列やオブジェクトは変えない
- `program_output`: ファイル全体の出力

## 主張の変更

なし。

## 意味論の範囲

`Eval.lean` は変えていない。読めるプログラムが増えた: Enumerable のクラスの `each` の、渡さなくてよい引数・`...`・値を2つ以上渡す `yield`、
lambda などがあるファイルの `each(&b)`。

## 信頼する基盤

読む前の書き換えに `harness/source_rewrite_enum_each.rb`（`EachParameterPass`・`EachValuesPass`）と、`harness/source_rewrite_modules.rb` の
`EachBlockPass` を足し、`YieldPass` が `each(&b)` を直す範囲を広げた。`harness/generator_check.rb --kind each`（`make check` の `generator-check`）と
`harness/source_rewrite_check.rb` が CRuby と比べる。値の数がそのまま見えるメソッドの表（`GeneratorPass::RAW`）は、前からの検査が CRuby と照合する。
