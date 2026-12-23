# クラスの値・equal?・ブロックつきの Array.new

docs/decisions/2026-12-22-class-values.md

## 補題と定理

- `ClassValueLemmas.lean`: `sameObj_eq`（`equal?` が真なら意味論でも同じ値）、`sameObj_ref`・`sameObj_ne`（同じ番地なら真、書き換えできる
  オブジェクトの番地が違えば偽）、`classCaseEq_class`（`x.class === x` は真）と、`x.class`・`name`・`equal?` の呼び出しの値 `dispatchO_class_*`・
  `dispatchO_same_*`
- `Specs/ClassChain.lean`: `add_call`（`c.add(k)` は `@n` を `k` 増やして `c` 自身を返す）、`chained_call`（`c.add(k).equal?(c)` は、`@n` を `k` 増やして必ず真）、全体の出力 `program_output`

## 主張の変更

- `TallyGroupLemmas.lean` の `tallyBodyE_eq`（`tally` の本体の書き下し）: `tally(h)` を意味論に足したので、引数があるときの枝が
  `outOfModelE "Enumerable#tally with a Hash"` から `tallyIntoE`（`h` に数を足して返す）に変わった。前の主張は新しい意味論では成り立たないので、
  系としては残らない。引数なしの `tally` の定理（`arr_tally_eql_call`・`range_tally_call`・`enum_tally_mw_call`）の主張は変えていない
- `Specs/EnumerableDefs.lean` の10本（`max_by`・`min_by`・`minmax_by`・`minmax` の `_call` と `_eq_builtin`、`minmax_strs_call`・`minmax_strs_eq_builtin`）:
  主張の文面は同じ。主張が名前で指す生成物 `EnumerableDefs.«__enum_max_by»` などの、エラーのメッセージに入る `x.class` の読み方が、`nil.%class(x)` から
  `nil.%conv("%class", x)` に変わった。もとの Ruby のファイルと結論は同じ
- `ExceptionCauseLemmas.lean` の `evalSend_class` を消した。`x.class` の読み方 `nil.%class(x)` は、Enumerator も扱う `nil.%conv("%class", x)` に
  まとめてなくなった。代わりは `ClassValueLemmas.lean` の `dispatchO_class`（`valueClass?` がクラスを決める値の `x.class`）

main（faea9ef7 に PR 471 を合わせた版まで）との照合は `scripts/statement_diff.rb` で行った。型が変わった定理は上の11本、消えた定理は `evalSend_class` の1本だけ。

## 意味論の範囲

クラスの値（`x.class`、値として書いたクラスの定数、`name`・`to_s`・`inspect`・`===`・`==`）、`instance_of?`、`equal?`、ブロックつきの `Array.new`、
引数の Hash に足す `tally`、Range のリテラルしか代入されない変数の `r % s`、引数なしの `print`。同じ中身の別のオブジェクトかどうかを意味論が
区別しない値の `equal?` は意味論の対象外。

誤りの修正: Time・Encoding・Mutex・Queue の `respond_to?` は、`false` ではなく意味論の対象外にした。書き換えできる String の `to_str` は自分を返す。
数と nil などの計算・比較のエラーのメッセージを CRuby に合わせた。Enumerator の `+` は NoMethodError ではなく意味論の対象外にした。

テストプログラム tests/programs/class_values.rb・object_identity.rb・array_new_block.rb・numeric_error_messages.rb・
class_value_scope.rb・class_chain.rb・module_instance_of_spinel_bugs.rb。

## 信頼する基盤

`harness/ast.rb` の読み替えを足した: `x.class`・`equal?`・`instance_of?`・クラスの定数を内部のメソッド `nil.%conv(...)` の呼び出しに、
`Array.new(n) { }` を `(0...n).map { }` に読む。クラスの定義が済んでいるかと、変数に Range のリテラルしか代入されないかも、ここで判定する。
減らしたもの: `x.class` を `nil.%class(x)` に読む読み替え。
狭めたもの: `utc`・`gmtime` を新しい値を返す `%getutc` に読むのは、受け手が `Time.at(...)` など Time を作る呼び出しのときだけにした。前は `f(t).utc`・
`a[0].utc` もこう読んでいて、変数や配列に残る Time が書き換わらず、`equal?` や `utc?` が CRuby と違った。いまは意味論の対象外。
