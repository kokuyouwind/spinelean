# 例外の中身と Range の残りの形

docs/decisions/2026-12-30-exception-range-rest.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| `Specs/TaggedExits.program_output` | tests/programs/tagged_exits.rb の全体の出力（bin/spinelean が作る） |
| `Specs/TaggedExits.throw_int`・`throw_skips`・`throw_uncaught` | 整数の札の `throw` は、内側から見て最初の同じ数の `catch` へ飛び、違う数は通り過ぎる。なければ UncaughtThrowError（`throw_int` の札は Fixnum に限る） |
| `Specs/TaggedExits.catch_receives`・`catch_passes` | `catch` は自分の深さあての印なら投げた値を返し、ほかは投げ直す |
| `Specs/TaggedExits.allowed_iff` | 任意の整数で、`(..limit).cover?(n)` は `n ≤ limit` と同じ |

## 主張の変更

凍結した主張は変えていない。補題を1つ弱めた。

- `dispatch_frange_include_range`（FloatRangeMoreLemmas.lean、`(lo..hi).include?(Range)` は false）に、前提「`lo` と `hi` がどちらも nil ではない」を
  足した。`nil..nil` は前は対象外で、値として作れなかった。CRuby の `(nil..nil).include?(1..2)` は TypeError になるので、前提がないと成り立たない。
  この補題を使う証明はほかにない

## 意味論の範囲

- `catch`・`throw` の札が Symbol でない形（文字列・数・nil・真偽値・オブジェクト。同一性で探す）と、`UncaughtThrowError#tag`・`#value`
- 例外の `name`。組み込みの例外クラスが持たない `status`・`key` などは NoMethodError
- 両端のない Range と、その `cover?`・`===`・`include?`・`step`・`%`
- `Range#cover?` に Range・Complex・数でない値を渡す形
- `step`・`%` の数でない幅、始まりのない Range の ArithmeticSequence の `begin`・`end`・`step`・`first`
- `clamp` に渡す、端のない Range と種類の違う端、`values_at` の範囲外の Range
- 新しく対象外にした形: 数の Range と Numeric の子クラスの値の `===`・`cover?`

## 信頼する基盤

- `harness/exception_names.rb`（新しい）: プログラムが作った NameError に名前の印をつける。名前を文字列で渡しうるファイルでは、文面に書いてある
  名前だけを意味論に渡す
- `harness/ast.rb`: `catch`・`throw` の札を値で渡す。`NameError.new(m, name)` を読む。変数の左辺が Range かもしれない `%` を内部の呼び出しに読む
- `harness/fresh_strings.rb`・`harness/exception_identity.rb`: 札の比較も、同一性を尋ねる呼び出しとして扱う
- `harness/source_rewrite_error_fields.rb`: `name` を扱わない。書き換えなしで読めるときに、書き換えた文面を選ぶ条件（`better?`）を持つ
- `harness/source_rewrite_core_bases.rb`: Numeric の子クラスがあるとき、数の Range の `===`・`cover?` の引数を調べる
- `harness/source_rewrite_range_values.rb`: 作り直す Range がほかの値として渡りうるとき、`cover?` の引数を調べる
- `harness/source_rewrite_visibility.rb`: 断る呼び出しの `&v` の値を、動かすときに調べる
- 消したもの: `harness/source_rewrite_error_names.rb`（`ErrorNamePass`）
- 検査: `exception-range-check`（`harness/exception_range_check.rb`）
