# String#reverse を定義し直したファイルの書き換え

決定の記録はない（誤りの修正だけ）。

## 意味論の範囲

`Eval.lean` は変更なし。`String#reverse` を定義し直したファイルで、受け取った `NoMethodError` の `message` に出るメソッドの名前が、
定義し直した `reverse` の結果になっていた。テストは `tests/programs/core_string_reverse.rb`。

## 信頼する基盤

読む前の書き換えは、名前を逆さに書いて `reverse` で戻す文面を足す。`LacksPass`・`ErrorFieldsPass`・`ConstantLookupPass`・`MarshalPass` は、
`Pass#reverse_redefined?` が真のファイルでは書き換えない。定義したクラスが決まらない `reverse` も、定義し直したものとみなす。
