# 標準入力を1文字・バイト数・区切りで読む（2026-12-24）

決定の記録は [docs/decisions/2026-12-24-stdin-pieces.md](../../decisions/2026-12-24-stdin-pieces.md)。

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`Specs.StdinStripCr.program_output_input`** | `tests/programs/stdin_strip_cr.rb` は、任意の入力について、標準入力から `"\r"` を除いたものを出す。前提なし |
| `Specs.StdinStripCr.get_char_nil`・`get_char_cons` | 1文字読むメソッドは、残りの標準入力の先頭の1文字を取り出す。残りがなければ nil |
| `inputLines_ne` | 標準入力の行は、どれも空でない（`InputLemmas.lean`） |

## 主張の変更

なし。

## 意味論の範囲

`Eval.lean` は変更なし。`$stdin` の `getc`・`getbyte`・`read(n)`・`gets(sep)` と、同じ単位で読むメソッドを読めるようになった。

## 信頼する基盤

`harness/source_rewrite_input_pieces.rb` が、これらの呼び出しを、行の配列（とバイト数）を読み書きする Ruby の定義に書き換える。
書き換えの前後が CRuby で同じに動くことは `harness/source_rewrite_check.rb`、意味論との一致は `harness/input_check.rb` で確かめる。
