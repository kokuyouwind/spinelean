# Kernel の変換関数の続き: Float の文字列、exception: false、ユーザーのオブジェクト

docs/decisions/2026-12-14-kernel-conversions-more.md

## 補題と定理

lean/SpinelSem/KernelConvMoreLemmas.lean に足した。

- `cstrToDbl_underscore`・`cstrToDbl_trailing_dot`・`cstrToDbl_to_f_prefix`・`cstrToDbl_buf_truncate`: 文字列の読み取りの例
- `dispatchO_float_str`・`dispatchO_float_nx_bad`・`dispatchO_integer_nx_bad`: `Float(s)` は `cstrToDbl` で読んだ値、
  `exception: false` なら読めない文字列は nil
- `dispatchO_integer_user_to_int`・`dispatchO_integer_user_to_i`・`dispatchO_array_user_none`: ユーザーのオブジェクトの変換

DenoteProof に `convChain_congr`・`convChain_eventually`（変換のメソッドを順に呼ぶ手順）と、それを使う `userConvO_congr`・
`userConvO_eventually`・`convO_congr`・`convO_eventually` を足し、`dispatchO_congr`・`dispatchO_eventually` の nil の場合を
`convO` に合わせた。KernelConvLemmas の `dispatchO_*` の証明の simp に `convO` などを足した（主張は同じ）。

## 主張の変更

なし。凍結した定理（Correct.lean）と既存の補題の主張は変えていない。

## 意味論の範囲

`Float(s)`・`String#to_f`（lean/SpinelSem/FloatParseOps.lean の `cstrToDbl`。16進で有効なビットが 53 を越えると対象外）、
`nil.%conv("Integer?" | "Float?", …)`（`exception: false`）、ユーザーのクラスのオブジェクトを渡す `Integer`・`Float`・`String`・
`Array`（`userConvO`。メソッドの表にない変換のメソッドは「ない」とみなす。`to_s` がなければ対象外）を足した。
テストプログラム `tests/programs/kernel_conv_more.rb`、差分テスト harness/kernel_conv_check.rb（Float の文字列とユーザーの
オブジェクトを足した）。

## 信頼する基盤

`harness/ast.rb` が、`Integer(x, exception: false)`・`Float(x, exception: false)` を `nil.%conv("Integer?", x)`・
`nil.%conv("Float?", x)` に読むようにした（`exception: true` は書かないのと同じ）。
