# `protected`・`private def f`・`private_class_method`（2026-12-24）

決定の記録は [docs/decisions/2026-12-24-visibility.md](../../decisions/2026-12-24-visibility.md)。

## 補題と定理

`lean/SpinelSem/Specs/AccountCompare.lean`（`tests/programs/account_compare.rb`。公理は `propext`・`Classical.choice`・`Quot.sound` だけ）。
`balance` は protected で、同じ `Account` の中からだけ読める:

- `richer_call`: `Account.new(a).richer?(Account.new(b))` は `b < a`
- `richer_irrefl`・`richer_asymm`: 自分より豊かではなく、互いに豊かになることもない
- `peek_call`: `Visitor#peek` は、残高によらず同じ NoMethodError になる。前提は、`Visitor` が何も継承・include していないこと
- `program_output`: ファイル全体の出力

補助の補題は `balance_call`・`account_class`・`account_isA`・`visitor_isA`。

## 主張の変更

なし。

## 意味論の範囲

`Eval.lean` は変更なし。読める Ruby が、`protected`・`public`・`private_class_method`、名前や `def` を渡す `private` と、
private・protected なメソッドを呼んで NoMethodError になる呼び出しに広がった。

## 信頼する基盤

`harness/source_rewrite_visibility.rb` が、Ruby ソースから意味論の AST への変換に加わる。

- 断られうる呼び出しを、漏れなく書き換えること。漏れると、CRuby では NoMethodError になる呼び出しが、意味論では通る
- 名前の値から呼ぶもの（`&:f`・`public_send`・`inject(:f)`）があるファイルを断ること
- 呼ぶ側の self のクラスを、書いた場所から正しく決めること

`AccountCompare` の定理は、書き換えた後の `balance`・`peek` についての主張。元の `protected` と同じであることは、`VisibilityPass` の信頼に含まれる。
