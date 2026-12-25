# 同一性か凍結が見えうる文字列リテラルを意味論に入れる（2026-12-25）

## 決めたこと

`s = "abc"; s << "d"` や `"abc".frozen?` のように、リテラルの同一性か凍結が見える形は、意味論の対象外で止まっていた。
`# frozen_string_literal: true` のないファイルのリテラルは、CRuby と Spinel で違うため。

| 書き方 | CRuby 4.0.4 | 固定した Spinel |
| --- | --- | --- |
| `"abc".frozen?` | false | true |
| `s = "abc"; s << "d"` | `"abcd"` | FrozenError |
| 中身の同じリテラルどうしの `equal?` | false | true |

`Eval.lean` の `nilConvO` に、内部の呼び出し `nil.%conv("%str_lit", "abc")` を1つ足した。CRuby モードでは書き換えできる新しい String、
Spinel モードでは凍結した String をヒープに作る。値としてのリテラル（`Expr.str`）の意味は変えない。

Spinel モードの、中身の同じリテラルどうしの `equal?` は、`harness/ast.rb` が `%same_frozen` に読むので、これまでどおり対象外で止まる。

## 確かめ方

型か数の合わない引数を渡した書き換えるメソッド 35 通り（`"abc" << 1.5`・`"abc".upcase!(1)` など）を、CRuby・Spinel・意味論で比べた。
CRuby モードは全部同じ例外になる。Spinel モードは、凍結の例外と引数の例外のどちらが先かがメソッドで違うので、対象外で止まる。

`harness/ast.rb` がこの呼び出しを出すのは、6番目のまとめの `harness/string_flow.rb` が入った後の変更から。
