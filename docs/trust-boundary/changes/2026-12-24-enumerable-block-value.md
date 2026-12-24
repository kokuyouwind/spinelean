# include Enumerable したクラスの `each` に返るブロックの値（2026-12-24）

決定の記録は [docs/decisions/2026-12-24-enumerable-block-value.md](../../decisions/2026-12-24-enumerable-block-value.md)。

## 補題と定理

`lean/SpinelSem/Specs/UntilAnswered.lean`（`tests/programs/until_answered.rb`。公理は `propext`・`Classical.choice`・`Quot.sound` だけ）:

- `count_call`: ブロックが真を返したら抜ける `each` を持つ `Asker` で、`Asker.new(n).count` は `n`。どんな自然数 `n` でも、整数のモードに収まり、
  繰り返しの上限より小さければ成り立つ。状態は変えない
- `each_yields_nil`: 値が nil のブロックには、`each` が `1, 2, …, n` をすべて順に渡す
- `program_output`: ファイル全体の出力

`lean/SpinelSem/EnumBlockValLemmas.lean`:

- `EachYieldsNil`: 値が nil のブロックに限った `each` の約束。`EachYields.nil` は、`EachYields` からこれが出ること
- `enum_count_nil_call`: `EachYieldsNil` を満たす `each` のクラスの `count` は、渡す要素の個数を返す

## 主張の変更

なし。

## 意味論の範囲

`include Enumerable` したクラスの `each` が `yield` の値を使うとき、Enumerable のメソッドが CRuby と同じ値を `each` に返すようにした。
前は `to_a`・`count`・`map` などで途中の値を返していた。`yield` の値を使わないクラスは変わらない。

値を使わず、ほかのオブジェクトの `each` を回すだけのクラスを先に定義し、値を使うクラスを後で定義するプログラムは、意味論の対象外で止まるように
なった。前は CRuby と違う値になることがあった。

## 信頼する基盤

変わらない。`harness/enum_block_value_check.rb`（`make check` の `enum-block-value-check`）が、この部分の意味論を CRuby と比べる。
