# `minmax`・`max(n)`・`Hash#delete` のブロックと、`sort_by.with_index` を読む（2026-12-24）

決定の記録は [docs/decisions/2026-12-24-block-twins.md](../../decisions/2026-12-24-block-twins.md)。

## 補題と定理

なし。

## 主張の変更

なし。

## 意味論の範囲

`Eval.lean` は変更なし。読める Ruby が、ブロックつきの `minmax`・`max(n)`・`min(n)`・`Hash#delete` と、`sort_by.with_index` などに広がった。

## 信頼する基盤

`harness/ast_block_twin.rb` の読み替えが加わる。元の呼び出しと、組み合わせた呼び出しの結果が違えば、元と違うプログラムについての証明になる。
確かめているのは `harness/block_value_check.rb`。
