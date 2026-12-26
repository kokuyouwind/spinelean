# 引数の形の残りを読む（2026-12-27）

決定の記録は [docs/decisions/2026-12-27-argument-forms.md](../../decisions/2026-12-27-argument-forms.md)。

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`ParcelQuote.quote_known`** | 重さがわかれば、省いた `rate` は 120 になる（tests/programs/parcel_quote.rb） |
| **`ParcelQuote.quote_unknown`** | 重さが nil なら、既定値の途中の例外を `quote` が受け取る |
| `ParcelQuote.fee_given`・`ParcelQuote.fee_given_unknown` | `rate` を渡せば、既定値は計算されない |
| `ParcelQuote.ready_ok` | 上の4つの前提の状態が、トップレベルを動かした状態であること |

## 主張の変更

変えていない。

## 意味論の範囲

`Eval.lean` は変更なし。読める Ruby が、呼び先の決まらない `f(**h)`、例外やブロックのある既定値、受け手の決まらない `xs.map { |*r| … }` などに広がった。
次の形は、前は CRuby と違う値になりえたが、対象外で止まる: `f(*a, a.pop, k: 1)` のように、`*a` の後ろの引数が配列を書き換えうる、キーワードのある呼び出し。

## 信頼する基盤

Ruby ソースから意味論の AST への変換で、`KeywordBoxPass`・`ProcPass`・`PackedProcPass`・`DataSplatPass`・`PlainFormPass` の読む範囲が広がる。
信頼するのは次の判定。

- キーワードの目印が、目印を受け取る def と `initialize` にだけ届くこと
- 受け手が Array・Hash・Range・String・数・Struct・nil なら、ブロックに渡る値の数が文面から決まること
- `each_with_index`・`with_object`・`inject`・`each_slice`・`each_cons` は、受け手が2つの値を渡しても1つの配列にまとめること
- `*a` の後ろの引数が、配列を書き換えうるかどうか（メソッドの名前で見る）

確かめているのは `harness/argument_form_check.rb`・`harness/keyword_box_check.rb`・`harness/proc_check.rb`・`harness/source_rewrite_check.rb`。
