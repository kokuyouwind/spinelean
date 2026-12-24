# BasicObject.new の値と、例外の name（2026-12-25）

決定の記録は [docs/decisions/2026-12-25-basic-object-new.md](../../decisions/2026-12-25-basic-object-new.md)。

## 補題と定理

なし。

## 主張の変更

なし。

## 意味論の範囲

`Eval.lean` は変更なし。読める Ruby が、`BasicObject.new` の値と、`NameError`・`NoMethodError` の `name` に広がった。

## 信頼する基盤

`harness/source_rewrite_error_names.rb` と、`harness/source_rewrite_blank_slate.rb` の `BlankNewPass` が、Ruby ソースから意味論の AST への変換に加わる。

- Ruby が自分で起こした NameError の `name` が、message に書かれた名前と同じこと。message を自分で書きうるファイルは書き換えない
- 足したクラス `Basic__sr_new` の名前が、表示する message のほかから見えないこと
- 文面を調べるとき、例外の message の決まり文句（`undefined method '` など）を空白とみなしても、メソッドの一覧を見る呼び出しを見落とさないこと
