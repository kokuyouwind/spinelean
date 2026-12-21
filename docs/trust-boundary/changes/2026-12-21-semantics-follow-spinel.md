# 意味論の Spinel モードを 3e1072e301 の Spinel に合わせる

docs/decisions/2026-12-21-semantics-follow-spinel.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`Specs.IntGcdOpen.fmod_eq_neg_fmod_neg`**・**`natAbs_fmod_lt`**・**`gcd_fmod`** | Ruby の `%`（`Int.fmod`）の余りの大きさと、`a, b = b, a % b` で最大公約数が変わらないこと（b が負でも） |
| **`Specs.IntGcdOpen.gcd_loop`** | 書き直した。符号つきの a, b の while は、b を 0、a を絶対値が `Int.gcd a b` の整数にして終わる（int_gcd_open.rb） |
| **`Specs.IntGcdOpen.fits_gcd`** | |x|, |y| がモードの範囲に収まれば `Int.gcd x y` も収まる |
| **`Specs.IntGcdOpen.gcd_body`** | 書き直した。本体は `Int.gcd x y` を返す（下の「主張の変更」） |

## 主張の変更

凍結した主張は変えていない。`Specs.IntGcdOpen.gcd_body` は、終わったときのローカル変数 a が `Int.gcd x y`（非負）から
「絶対値が `Int.gcd x y` の整数 g」に変わったので、終わりの状態を `∃ g` で書く形にした（返り値・前提は前と同じ）。
`gcdSt` の a, b は Nat から Int にした。`gcd_table`・`gcd_send`・`lcm_send`・`Specs.IntArrays.int_gcd_send` の主張は変えていない。

## 意味論の範囲

Spinel モードを 3e1072e301 の Spinel に合わせた: `0 ** NaN` は 0.0、`Float#denominator` は整数の Float で 1・分母が 2^63 以上で
RangeError、`Float#numerator` は分子が int64 に収まれば値（-2^63 も）、`Integer#gcd` は符号つきのまま割る本体（int64 の最小値でも
結果が収まれば値）、負の Float の `**` の無限大・大きな整数の指数は C の `pow` の値、`Float#round(n)` の -0.0、
`(1..Float::INFINITY).size`・`count` の Infinity。以前は対象外だったもの（分母が 2^63 以上の Float、負の底の `**`、round の -0.0、
Range の size の Infinity）意味論の中に入った。

## 信頼する基盤

変えていない。
