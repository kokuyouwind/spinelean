# `&` で渡す値を読む（2026-12-25）

決定の記録は [docs/decisions/2026-12-25-block-arguments.md](../../decisions/2026-12-25-block-arguments.md)。

## 補題と定理

`lean/SpinelSem/Specs/ShippingQuote.lean`（`tests/programs/shipping_quote.rb`）:

- `program_output`: 全体の出力（CRuby モードと Spinel モードで同じ）
- `gift_quote`: `super(price) { |x| fee.call(x) + 300 }` と書いた `quote(price, &fee)` は、`fee.call(price)` の値に 300 を足して返す。`fee` は、
  `price` を渡すと値を1つ返し、状態を変えないどんなブロックでもよい
- `base_quote`・`tenth_quotes`・`total_gift`: 上のメソッドと、`price / 10` を渡すブロックと、合わせた `price / 10 + 300`

依存する公理は `propext`・`Classical.choice`・`Quot.sound` だけ。

## 主張の変更

なし。

## 意味論の範囲

`Eval.lean` は変更なし。`&` で渡す Symbol・Method・Hash と、呼び先が実行時に決まる `f(&b)` が、読む前の書き換えで動くようになった。

## 信頼する基盤

`harness/source_rewrite_block_arguments.rb` が、Ruby ソースから意味論の AST への変換に加わる。`harness/ast_block_pass.rb`・
`harness/source_rewrite_send.rb`・`harness/source_rewrite_packed_procs.rb` は、分ける形を足した。ここに誤りがあると、元と違うプログラムについての
証明になる。

- `:sym.to_proc` の代わりの lambda が、渡された値の数ごとに `x.sym`・`x.sym(y)` と同じ値・例外になること
- 引数 `&__sr_blk` を足した def の動きが、ブロックを渡さない呼び出しと、`parameters` などを使わないファイルで変わらないこと
- `f(…, &b)` から `&b` を外すのは、呼び先のどれもブロックを使わないときだけであること

`harness/ast.rb` の誤りを1件直した。`super` に書いたブロックが Proc になるとき、とらえる変数を調べていなかった（決定の記録の「見つけた誤り」）。

検査は `make block-argument-check`（`harness/block_argument_check.rb`）で、書き換えの前後と意味論をランダムなプログラムで比べる。
