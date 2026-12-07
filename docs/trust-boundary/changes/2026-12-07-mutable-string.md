# 書き換えできる String

docs/decisions/2026-12-07-mutable-string.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`Specs.MutableString.grow_call`** | 番地 `a` の書き換えできる String（中身 `t`）への `grow(v)`（`v << "x"`）は、同じ String を返し、番地 `a` の中身だけを `t ++ "x"` にする（`tests/programs/mutable_string.rb`） |
| **`Specs.MutableString.wrap_call`** | `wrap(s)`（`out = String.new("<"); out << s << ">"; out`）は、中身が `"<" ++ s ++ ">"` の新しい String をヒープの末尾に作って返す |
| `Specs.MutableString.program_output` | `mutable_string.rb` 全体の出力（生成） |
| `dispatchO_str_new` | `.str` への `dup`・`%str_new` はヒープの末尾に `.strBuf` を作る |
| `Value.isStrRef_*`・`strDeref_*` | 書き換えできる String の参照の判定と、中身を読む `strDeref` の値ごとの形（`rfl`） |
| `strSendO_congr`・`strSendO_eventually`・`strRefSendO_congr`・`strRefSendO_eventually` | `DenoteProof` の `dispatchO_congr`・`dispatchO_eventually` の新しい場合の部品 |

## 主張の変更

凍結した主張は変えていない（`DenoteCorrect`・持ち上げの定理などは `HeapObj`・`dispatchO` の場合分けに依らない）。

既存の補題のうち、次のものは新しい意味論では元の主張が成り立たなくなったので、前提を足すか右辺を変えた（弱める変更なので PR で承認を待つ）。

STATEMENT_LIST

## 意味論の範囲

- `HeapObj.strBuf` を足し、書き換えできる String を `.ref "String" a` で指す。`String.new`・`String.new(s)`・`s.dup`・リテラルに書いた `+"..."` が作る
- `<<`・`concat`（String と 0〜127 の Integer）、`prepend`・`replace`（String）、`clear` が書き換える（`strOwnO`）
- 書き換えできる String への組み込みのメソッドは、自分と引数をいまの中身にして `.str` と同じに呼ぶ（`strRefSendO`）。`+s` は自分
- 中身を読む: `binopO`（左辺が書き換えできる String で右辺が文字列か String）、`eqH`、`puts`・`p`・`print`・式展開、`Array#join`
- 意味論の対象外にしたもの（`strRefPure`）: `"a" + s`・`"a" == s`（左辺が値）、`s * 3`（右辺が数）、`-s`、`raise s`、`case s when "a"`、
  `.str` への `<<` など（リテラルは Spinel で凍結・CRuby で chilled、計算の結果は同一性を持たないため）
- `SpinelRun` の項の出力に `.strBuf` を足した
- テストプログラム `tests/programs/mutable_string.rb` を足した（CRuby・Spinel・意味論の出力が一致する）

## 信頼する基盤

`harness/ast.rb`: `String.new`・`String.new(x)`（ユーザーが String を定義していないとき）と、レシーバが文字列のリテラル（式展開を含む）の
`+@` を、内部のメソッド `%str_new` の呼び出しに読む。`SENDS` に `concat`・`dup`・`replace`・`clear` を、String の開いたクラスの名前に
`dup`・`<<`・`concat`・`prepend`・`replace`・`clear`・`size` を足した。
