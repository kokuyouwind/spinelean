# 64 ビットを超える計算を、CRuby と Spinel のそれぞれの結果にする

docs/decisions/2026-12-25-int-overflow.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`checked_add_call`** | 64 ビットの2つの整数の `checked_add(a, b)` は、和が範囲に収まれば和、収まらなければ（Spinel モードだけ）nil（Specs/CheckedAdd.lean） |
| `ratOpE_div_overflow` | Spinel モードで、もとの整数が収まり、約分した結果が収まらない Rational の割り算は RangeError（Specs/RatioOf.lean） |
| `sumStopO_congr`・`sumStopO_eventually`・`sumStopO_of_iter` | ブロックつきの `sum` の途中の例外を、そのまま伝える形にした分の補題 |

## 主張の変更

弱めたものと、前提を足したものはない。`rescueM_caught`・`rescueM_caught_var`・`rescueLoop_caught`・`rescueLoop_retry` から、前提「Spinel モードの
整数の桁あふれの例外でない」を外した（強める変更。前の主張は系として従う）。桁あふれの RangeError も、ほかの例外と同じに捕まえるため。
`intRoundN_neg` の前提 `Fits` は、使わなくなったが残した。

## 意味論の範囲

- `while` の中で増えないプログラムの桁あふれは、Spinel モードで RangeError に決まる（前は対象外）
- 桁あふれの RangeError を `rescue`・`ensure` で受け止められる。Bignum の型になりうるプログラムでは `%range_rescue` が対象外にする
- 分子・分母が 64 ビットの外の Rational、`Integer(rational)`、大きすぎる累乗、`Math.ldexp` の大きい指数、2^53 を超える `fdiv`
- 直した誤り: `Array(x)` で `to_a` が nil を返すと、その中の出力と書き換えが消えた。並べ替えの比べる処理が止まるとき、CRuby と違う出力が残った
- Spinel モードの Rational: `div`・`%` は途中の分数が収まらなくても値になる。`to_f` は、分子と分母をそれぞれ Float にして割る
- 対象外のまま: Complex の大きい部分、ブロックなしの `Rational#step`、型が決まらない値の桁あふれ

テストは int_growth_loop.rb、int_overflow_rescue.rb、big_rational.rb、pow_too_large.rb、do_while_growth.rb、conversion_nil_state.rb、int_overflow_dropped_arg.rb、checked_add.rb、rational_zero_power.rb と `make int-growth-check`。

## 信頼する基盤

- `harness/ast_growth.rb` を足した。Spinel が必ず Bignum の型にする計算に印（`"exact": true`）をつける。`lean/SpinelDecode.lean` は、対象外に
  なったら、印のついた計算を正確な計算にして動かし直す（結果が変わるのは、印のついた計算が桁あふれしたときだけ）。印が誤ると、Spinel が RangeError にするところで値が出る。
  証明の対象の AST には印を使わないので、定理には影響しない。`make int-growth-check` が Spinel と比べて確かめる
- `lean/SpinelDecode.lean` が、桁あふれを受け止めうる `rescue`・`ensure` に検査を足す。検査は対象外にするだけで、値を変えない。
  Spinel が使わずに捨てる引数（`fetch` の既定値など）の計算にも、同じ検査を足す
