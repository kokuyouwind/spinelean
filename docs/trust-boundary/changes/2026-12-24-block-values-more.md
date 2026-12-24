# 中身のわからない `&k` を渡せる形を広げる（2026-12-24）

決定の記録は [docs/decisions/2026-12-24-block-values-more.md](../../decisions/2026-12-24-block-values-more.md)。

## 補題と定理

なし。

## 主張の変更

なし。

## 意味論の範囲

`Eval.lean` は変更なし。読める Ruby が、渡す値の数が場所で変わるメソッド、`Enumerator`、`Enumerable` のクラス、`Hash` に渡す lambda、
`chunk` などに `&k` を渡す形に広がった。

## 信頼する基盤

`harness/ast_block_pass.rb` が Ruby から意味論の AST への変換で受け持つ範囲が広がった。ここに誤りがあると、元と違うプログラムについての証明になる。

- メソッドごとの、ブロックに渡る値の数の表と、`Hash` が lambda に渡す形の表
- 渡る値の数がわからないとき、proc の引数の数に合わせて受け取ること

確かめているのは `harness/block_value_check.rb`。
