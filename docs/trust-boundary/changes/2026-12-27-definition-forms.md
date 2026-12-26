# メソッドの定義のしかたの残りを読む（2026-12-27）

決定の記録は [docs/decisions/2026-12-27-definition-forms.md](../../decisions/2026-12-27-definition-forms.md)。

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`SeatCounter.take_call`** | `counter.left -= n` は引いた値を返し、残りをその値と 0 の大きいほうにする（tests/programs/seat_counter.rb） |
| `SeatCounter.left_run`・`SeatCounter.set_run`・`SeatCounter.take_never_negative` | 読むメソッドと代入のメソッドの仕様、残りが負にならないこと |

## 主張の変更

変えていない。

## 意味論の範囲

`Eval.lean` は変更なし。読める Ruby が、代入のメソッドへの複合代入、関係のないクラスにだけある名前の呼び出し、大文字の名前のメソッドなどに広がった。

## 信頼する基盤

Ruby ソースから意味論の AST への変換に、`harness/source_rewrite_capital_names.rb` が加わり、`OperandPass`・`BareCallPass`・`TopNamePass`・
`OwnNewPass`・`ConvertPass`・`OperatorPass` の読む範囲が広がる。信頼するのは次の判定。

- 受け手のない呼び出しの名前を、そのクラス・上のクラス・入れたモジュール・下のクラスが持たないこと
- 名前を変えたメソッドの名前が、例外のメッセージや Symbol から見えないこと
- `rescue` に書いたクラスが、NoMethodError を受け取らないこと
- 組み込みのクラスを開いた本体が、足した def のほかに何も変えないこと

確かめているのは `harness/definition_check.rb`・`harness/bare_call_check.rb`・`harness/source_rewrite_check.rb`。
