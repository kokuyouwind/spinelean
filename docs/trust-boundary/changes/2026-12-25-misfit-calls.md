# 組み込みのメソッドが受け取らない呼び出しと、キーワード引数の名前の重なりを読む（2026-12-25）

決定の記録は [docs/decisions/2026-12-25-misfit-calls.md](../../decisions/2026-12-25-misfit-calls.md)。

## 補題と定理

`lean/SpinelSem/Specs/RegisterBill.lean` に、`tests/programs/register_bill.rb` の仕様を足した。

- `program_output`: 全体の出力
- `charge_no_block`: ブロックなしの `Register.charge(price, count)` は LocalJumpError になる（前提: 掛けた結果が整数の範囲に収まる）
- `bill_no_block`: ブロックを渡さない `bill` は、`Register.charge` の LocalJumpError で止まる（前提は同じ）

## 主張の変更

なし。`FromRuby/BankersRound.lean`・`RingBell.lean`・`StringForms.lean` は、書き換えが足す関数が変わったので作り直した。仕様の主張は同じ。

## 意味論の範囲

`Eval.lean` は変更なし。読める Ruby が、ないメソッドの NoMethodError、個数の合わない `*x` の ArgumentError、クラスの関数や `Enumerable` を include した
クラスの値に渡す `&b`、組み込みと同じ名前の自作のメソッドに渡すキーワード引数、`"\r"` を含む段落などに広がった。

トップレベルの `def` と同じ名前のメソッドを組み込みのクラスに足し、`rescue` もあるファイルは、読まなくなった（NoMethodError の文が CRuby と違った）。

## 信頼する基盤

Ruby ソースから意味論の AST への変換が広がった。新しいファイルはない。ここに誤りがあると、元と違うプログラムについての証明になる。信頼するのは次の判定。

- 書き換えが書く NoMethodError・ArgumentError・TypeError の文が、CRuby と同じこと
- 同じ名前のメソッドを、ファイルのほかのところで作っていないこと（`CorePass#made_elsewhere?`・`KeywordBoxPass#missing_on_core`）
- 組み込みの `new` が受け取る引数の数（`SplatPass::NEW_COUNTS`）
- `lines("")` の段落の分け方（`StringFormPass::PARAGRAPHS`）

確かめているのは `harness/misfit_call_check.rb` と `harness/source_rewrite_check.rb`。

`...` で受け取るメソッドは、受け取る引数の数に上限がないものとして数える（`tests/programs/misfit_forwarding.rb`）。

引数の数が合わない例外と、メソッドがない例外は、`&(式)` の式を動かしてから起きる。式が何かを動かしうるときは、例外に書き換えない
（`Pass#quiet_block?`、`tests/programs/review_argument_order.rb`）。

メソッドが受け取った `&b` は、同じ名前に代入し直していないときだけ、動かしても何も起きないものとして扱う（`Pass#own_block?`）。

上のクラスを開き直して、下のクラスより後で Comparable の比較を足す形は読まない（`harness/ast_class_body.rb`。意味論は、下のクラスの比較に使わない）。
見つけた形は `harness/rewrite_found.rb` に置いた。
