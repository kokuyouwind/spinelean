# Kernel の変換関数と nil の to_a・to_h・nil?

docs/decisions/2026-12-14-kernel-conversions.md

## 補題と定理

lean/SpinelSem/KernelConvLemmas.lean に足した。

- `strictInum_digits`: 0 で始まらない数字の並びは、正の基数でも基数 0（10進）でも、前後の空白と `-` の符号を許してその値
  （`strictDigits_cons_digit`・`strictDigits_digits`・`strictDigits_underscore`・`strictDigits_spaces`・`strictDigits_digits_spaces`）
- `dispatchO_integer_int`・`dispatchO_integer_float`・`dispatchO_integer_str`・`dispatchO_float_int`: `Integer(n)` は n、`Integer(x)` は
  `x.to_i`、`Integer(s)` は `strictInum` で読んだ数、`Float(n)` は `n.to_f`
- `dispatchO_nil_to_a`・`dispatchO_nil_to_h`・`dispatchO_array_nil`・`dispatchO_array_ary`・`dispatchO_array_range`

既存の補題 `dispatchO_nil`・`dispatch_nil` に前提 `(f = "to_a") = False`・`(f = "to_h") = False`・`(f = "%conv") = False` を足した
（どれも `by simp` の自動の引数で、使う側は変わらない）。`Value.builtinSend` の nil の場合にも同じ3つの名前を除いた。
DenoteProof の `dispatchO_congr`・`dispatchO_eventually` に nil の場合を足した。

## 主張の変更

`dispatchO_nil`・`dispatch_nil` に前提を足した（意味論に nil の新しいメソッドを足したため。nil の `to_a`・`to_h`・`%conv` は
前は意味論の対象外で、この補題で書き換えられる結論は意味論の対象外のエラーだった）。凍結した定理（Correct.lean）は変えていない。

## 意味論の範囲

`nil.to_a`・`nil.to_h`、内部のメソッド `nil.%conv("Integer" | "Float" | "String" | "Array", x, …)`、`Symbol#intern` を足した。
テストプログラム `tests/programs/kernel_conv.rb`、差分テスト harness/kernel_conv_check.rb（make check の kernel-conv-check）。

## 信頼する基盤

`harness/ast.rb` が、レシーバなしの `Integer(…)`・`Float(x)`・`String(x)`・`Array(x)` を `nil.%conv("C", …)` に、
`x.nil?` を（`nil?` を定義したクラスがなければ）`x.is_a?(NilClass)` に読むようにした。
