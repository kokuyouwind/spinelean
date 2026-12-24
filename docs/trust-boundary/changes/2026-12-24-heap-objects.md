# `initialize` の中の self と、読めても動かない組み込みのメソッドを補う（2026-12-24）

決定の記録は [docs/decisions/2026-12-24-heap-objects.md](../../decisions/2026-12-24-heap-objects.md)。

## 補題と定理

`lean/SpinelSem/Specs/SpanWidth.lean`（`tests/programs/span_width.rb`。公理は `propext`・`Classical.choice`・`Quot.sound` だけ）:

- `span_new`: `Span.new(a, b)` は、`@width` に `|b - a|` を持つオブジェクトをヒープの末尾に置く。`initialize` が、作りかけの自分の `distance` を
  呼んで計算する。ほかのオブジェクトと出力は変わらない。Spinel モードでは、`|b - a|` が 64 ビットに収まることを前提にする
- `distance_partial`: `@low` と `@high` だけを代入した `Span` の `distance` は、2つの端の間の長さ
- `program_output`: ファイル全体の出力

## 主張の変更

なし。

## 意味論の範囲

`Eval.lean` は変更なし。`initialize` の中の self・自分のメソッド・proc、オブジェクトの `equal?`、Struct・Data の `deconstruct_keys`、文字列や Float からの
`Rational()`・`Complex()` が値になる。

## 信頼する基盤

- `harness/ast.rb` の `heap_classes`: ヒープに置くクラスを文面から選ぶ。選び落としたクラスは対象外で止まる
- `harness/source_rewrite_fill.rb`: `Rational()`・`Complex()`・`deconstruct_keys` の代わりに入れる、Ruby で書いた定義。CRuby と同じ値・同じ例外を返すこと。
  ほかの書き換えと違い、そのままで読めるファイルにも使う。`fill-check` と `source-rewrite-check` が、書き換えの前と後を CRuby で比べる
- `harness/ast_pattern.rb`: Hash のパターンの `**rest` を、写しからキーを消す形に読む
