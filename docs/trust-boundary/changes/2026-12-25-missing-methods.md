# 本当にない名前の呼び出しと `respond_to?`（2026-12-25）

決定の記録は [docs/decisions/2026-12-25-missing-methods.md](../../decisions/2026-12-25-missing-methods.md)。

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| `Specs.OptionalPrice.program_output` | `tests/programs/optional_price.rb` 全体の出力（2つのモードで同じ） |
| `book_price` | `Book.new(price)` の値段は、どんな値でも price |
| `int_zero`・`str_zero`・`float_zero`・`bool_zero`・`nil_zero` | `price` を持たない Integer・String・Float・true と false・nil は、NoMethodError を `rescue` が受けて 0 |

「ない」と言い切る判断（`absentErr?`・`isMadeName`）は、カーネルが計算できる定義にしてあるので、ファイル全体の出力の定理は、ないメソッドを
呼ぶプログラムでも `run_output` で出せる。

公理は `propext`・`Classical.choice`・`Quot.sound` だけ。

## 主張の変更

変えていない。前提も足していない。

## 意味論の範囲

前は意味論の対象外で止まり、いまは値か例外になる形。一覧は決定の記録の 2 にある。

- ファイルのクラスのオブジェクト・クラスの値・組み込みの値に、CRuby も持たない名前を呼ぶ形は NoMethodError
- `respond_to?` は、クラスの値・Struct・Enumerator・Regexp・Proc・例外などでも true・false
- 定義していない `===`・`<=>`、入れ子の `send`、`5 =~ /x/`
- String の値への、CRuby も持たない名前のブロックつきの呼び出しも NoMethodError

## 信頼する基盤

- `lean/SpinelSem/CoreMethodData.lean` の表を、Enumerator・Struct・例外クラスなど約 40 のクラスと、組み込みのクラスの値の関数に広げた。
  作り方と照合は前と同じ（`harness/tables_check.rb`、`make check` の `tables-check`）。表に抜けがあると、CRuby では動く呼び出しが
  NoMethodError になる
- `partialLibraryClasses`（`Eval.lean`）: `harness/library_sources/` の定義を使う分だけ入れるクラスの名前。手で書いた表で、`tables-check` が
  そのフォルダのファイルと照らす
- `harness/source_rewrite_error_fields.rb`: クラスの値に `key`・`receiver` などを呼んだときの文を `for class K` に直した
