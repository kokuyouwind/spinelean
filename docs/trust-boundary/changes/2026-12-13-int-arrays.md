# Integer の配列を返すメソッドと gcd・lcm

docs/decisions/2026-12-13-int-arrays.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`int_gcd_send`** | プログラムが `Integer#gcd` を定義していなければ、`x.gcd(y)` は組み込みの本体を動かして `Int.gcd x y` を返し、状態を変えない（`Specs/IntArrays.lean`） |
| `intGcdM_eq` | 組み込みの `Integer#gcd` は tests/programs/int_gcd_open.rb の `class Integer` の `gcd` と同じメソッド（`rfl`） |
| `table_builtin_call_pure` | 組み込みのメソッドの表のメソッドの呼び出しを本体の実行に書き換える（`table_call_pure` の、プログラムのメソッド表にないときの形） |
| `evalSend_divmod_q_int`・`evalSend_divmod_q_float` | `divmod` の商は、Integer の w なら `div`、Float の w なら `flodivmod` の商（`floDivmodQ`）を Integer にしたもの |
| `Specs.IntGcdOpen.gcd_body` | `gcd_table` の証明から本体の実行の部分を切り出した（`gcd_table` の主張は同じ） |
| `Specs/IntArrays.lean` | tests/programs/int_arrays.rb 全体の出力 |

## 主張の変更

変えていない。

## 意味論の範囲

Integer の `digits`・`divmod`・`coerce`・`gcd`・`lcm`・`gcdlcm`（本体を意味論の式で書いた `intArrMethods` を `builtinEnumTable` に置く。
`divmod` の商は内部の `%divmod_q`）。例外クラスに `Math::DomainError` を足した。Integer でない `digits` の base と、数・nil・true・false で
ない `coerce` の引数は意味論の対象外。プログラムが `class Integer` で同じ名前を定義すれば、そちらが呼ばれる（CRuby と同じ）。
テストプログラム tests/programs/int_arrays.rb、ランダムな差分テスト harness/int_arrays_check.rb（make check の int-arrays-check）。

## 信頼する基盤

`harness/ast.rb` の `SENDS` に上の名前、`EXC_CLASSES` に `Math::DomainError` を足した。
