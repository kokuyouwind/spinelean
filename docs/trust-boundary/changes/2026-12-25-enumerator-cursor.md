# 途中から続けて進める `Enumerator.new` を読む（2026-12-25）

決定の記録は [docs/decisions/2026-12-25-enumerator-cursor.md](../../decisions/2026-12-25-enumerator-cursor.md)。

## 補題と定理

なし。

## 主張の変更

なし。

## 意味論の範囲

`Eval.lean` は変更なし。読める Ruby が、出力・代入・例外・`ensure` のある `Enumerator.new` の `next`・`peek`・`feed` などに広がった。

## 信頼する基盤

Ruby ソースから意味論の AST への変換に、次が加わる。ここに誤りがあると、元と違うプログラムについての証明になる。

- `harness/source_rewrite_cursors.rb`: `Enumerator.new` の本体を Fiber に移すこと、値を1つずつ渡す `each`、`next`・`peek`・`feed`・`rewind`・`size`・`zip` の代わりの関数、
  2つ以上の値をまとめて渡し、受けたブロックで元の数に戻すこと
- `harness/source_rewrite_fibers.rb`: 書き換えが足した Enumerator の `each` があっても、配列や範囲の `each` の中の `Fiber.yield` を読むこと

一方で、`harness/source_rewrite_generators.rb` は、`$~` を読むファイルの、本体で正規表現を当てる `Enumerator.new` を書き換えなくなった（前は、外の `$1` が違う値になっていた）。

確かめているのは `harness/generator_check.rb --kind cursor` と `harness/source_rewrite_check.rb`。
