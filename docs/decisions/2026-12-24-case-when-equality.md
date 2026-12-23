# `case` の数のパターンが、オブジェクトの `==` を呼ぶ（2026-12-24）

## 決めたこと

`case obj` の `when 2` は `2 === obj` で、CRuby と Spinel は obj が数でなければ `obj == 2` を呼ぶ。意味論の `case`（`Expr.caseWhen`）は
メソッドを呼ばないので、`==` を定義したクラスや Comparable を include したクラスのオブジェクトをいつも偽にしていた。

意味論（`Eval.lean`）は変えず、`==` が呼ばれうるプログラムでは、読む側で `case` を `if` と `==` に直す。

```ruby
case x                       (t = (x);
when 1, 2 then "low"         if (1 == t) || (2 == t) then "low"
when "high" then "text"      elsif ("high" == t) then "text"
when 3..5 then "range"       elsif ((3..5) === t) then "range"
end                          end)
```

| 形 | 読み方 | 場所 |
| --- | --- | --- |
| 数のパターンを持つ `case/when` | 上の `if` | `CasePass`（`harness/source_rewrite_splat.rb`） |
| `case/in` の数のパターン | `2 == v` | `value_pat`（`harness/ast_pattern.rb`） |
| 数のリテラルを受け手に書いた `2 === v` | `2 == v` | `harness/ast.rb` |

書き換えるのは、`def ==` を持つか Comparable を include するクラスがあるファイルだけ。ほかのファイルの読み方は変わらない。

`2 == t` から先は、もとからある仕組みが受け持つ。Comparable なら `Expr.opCall` が右辺の `==` を呼び、`def ==` なら `OperatorPass` の
関数 `__sr_eq` が呼ぶ。

## `Eval.lean` を変えなかった理由

- `==` を定義したクラスは、意味論に届く前に `OperatorPass` が別の名前のメソッドに直している。`caseWhen` を直しても、その名前を知らない
- Comparable では、`binop` を直さずに `opCall` を読み分けると[決めてある](2026-12-02-module-comparable.md)。`case` もそれに揃う
- `caseWhen` の評価を使う補題が 40 以上のファイルにある。全体のビルドもやり直しになる

## 書き換えないとき

次のどれかがあれば `case` を残す。残った `case` は、読めない書き方として断る。偽と決めて進むことはない。

- 数のほかのパターンに、このファイルの `==` を呼びうるものがある（定数、変数、文字列の範囲）
- ファイルが、組み込みのクラスかトップレベルで `==`・`===` を定義している
- 対象かパターンにヒアドキュメントがある

文字列の範囲を外すのは、`("a".."c") === obj` が `"a" <=> obj` から `obj <=> "a"` を呼び、`Object#<=>` が `obj == "a"` を呼ぶから。
`def ==` のあるファイルでは、前は文字列の範囲を持つ `case` も読んでいた。これも断るようにした。

対象は、変数でもいつも新しい変数に写す。呼んだ `==` が、途中でインスタンス変数などを書き換えることがある。

## 残したもの

意味論の中で、同じ理由で偽になる形がほかにもある。`v` は Comparable を include したクラスのオブジェクト。直すには `Eval.lean` を変える必要がある。

- `[2].include?(v)`・`[2].count(v)`・`[2].delete(v)`・`[v].any?(2)`・`[[2, 1]].assoc(v)`
- 変数を受け手にした `n === v` と、`in ^n`

数の範囲とオブジェクトの `(1..4) === obj` は、これまでどおり意味論の対象外で止まる。

## Spinel との違い

Spinel は、プログラムのどこにも `==` がないと、`when 2` で Comparable の `==` を呼ばずに偽にする。`==` を1回でも書くと呼ぶ。
`2 === obj` は NotImplementedError になる。どちらも `tests/programs/case_comparable_spinel_bugs.rb` に置いた。

## 確かめ方

- `tests/programs/case_user_equality.rb`（`def ==`）と `case_comparable.rb`（Comparable）で、CRuby・Spinel・意味論の出力が一致する
- `harness/splat_check.rb` の4本に1本を、`==` と `<=>` が呼ばれるたびに出力するオブジェクトを `case` で調べるプログラムにした。
  4つのシードの 8,000 本のうち、この形で書き換わった 812 本は、書き換えの前後で全部同じだった。文字列の範囲の誤りは、この検査で見つけた
- 同じ作り方の 48 本を意味論で動かした。読めた 23 本に CRuby と違うものはなかった（9 本が一致、14 本は数の範囲で対象外）
- Spinel のテストと `tests/programs/` などから `==`・Comparable などを含む 2,212 本を選び、前後の AST を比べた。読める本数は 486 本のまま、
  読めるものの AST は全部同じだった
