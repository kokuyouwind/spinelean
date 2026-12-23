# 読む前の文面の書き換え（2026-12-23）

決定の記録は [docs/decisions/2026-12-23-source-rewrite.md](../../decisions/2026-12-23-source-rewrite.md)。

## 補題と定理

`lean/SpinelSem/Specs/KeywordPrice.lean`（`tests/programs/keyword_price.rb`。公理は `propext`・`Classical.choice`・`Quot.sound` だけ）:

- `price_call`: `price(unit, qty: qty, off: off)` は、値引きが合計を超えなければ `unit * qty - off`、超えれば 0 を返す（Spinel モードでは積と差が 64 ビットに収まることが前提）。
- `price_default`: `qty: 1, off: 0` で呼ぶと、0 以上の `unit` がそのまま返る。
- `price_bounds`: 合計と値引きが 0 以上なら、返る値は 0 以上で合計を超えない。
- `program_output`: ファイル全体の出力。

定理が述べているのは、書き換えた後のメソッド `price(unit, qty, off)` について。キーワード引数の呼び出しが、この位置の引数の呼び出しになることは、下の信頼する基盤に入る。

## 主張の変更

なし。

## 意味論の範囲

`Eval.lean` は変更なし。読める Ruby が、決定の記録の表にある形のぶんだけ広がった。

## 信頼する基盤

`harness/source_rewrite.rb` が加わった。Ruby ソースから意味論の AST への変換の一部で、ここに誤りがあると、元と違うプログラムについての証明になる。書き換えの前と後を CRuby で動かして比べる `harness/source_rewrite_check.rb` で支える（`tests/programs/` と Spinel のテストで、文面が変わる 3,752 本のうち、比べられない 14 本を除いて全部同じ）。
