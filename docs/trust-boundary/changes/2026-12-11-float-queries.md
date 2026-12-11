# Float の問い合わせと割り算の仲間

docs/decisions/2026-12-11-float-queries.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`evalSend_float_abs` ほか** | `abs`・`magnitude`・`zero?`・`positive?`・`negative?`・`nonzero?`・`integer?`・`finite?`・`infinite?`・`nan?`・`abs2`・`to_int`・`next_float`・`prev_float`・`fdiv`・`quo`・`modulo`・`div`・`remainder` を `evalSend` に当てた形（FloatQueryLemmas.lean） |
| **`isNaN_eq_cmp_none`・`lt_posZero_left`・`lt_posZero_right`** | `nan?`・`positive?`・`negative?` は `x <=> 0.0` の結果（nil・1・-1）で決まる |
| **`isFinite_eq`** | `finite?` は NaN でも無限大でもないこと |
| **`nextUp_one`・`nextDown_nextUp_one`・`nextUp_max` ほか** | `next_float`・`prev_float` の値の例（`1.0` の隣、0 の隣、最大の値と無限大の行き来） |
| **Specs/FloatQueries.lean** | `sign_of_call`（`x <=> 0.0` と同じ向き、NaN は nil）・`kind_call`（NaN・無限大・有限の3つに分かれる）・`safe_div_call`（ZeroDivisionError を起こさず、y が 0 なら nil、ほかは `(x / y).floor`）と全体の出力 |

## 主張の変更

変えていない。

## 意味論の範囲

Float の上のメソッド（`floatSendMore`。`next_float`・`prev_float` の関数は FloatQueryOps.lean）。`remainder` は CRuby モードが
`num_remainder`（`x % y` から y を引き直す）、Spinel モードが C の `fmod` で、モードによって値が違う（決定の記録の「Spinel との差」）。
`divmod`・`between?`・`clamp`・`eql?` と、`round`・`floor`・`ceil`・`truncate` の Float の桁数は意味論の対象外のまま。
テストプログラム tests/programs/float_queries.rb（定理の対象）・float_queries_all.rb・float_remainder_mode.rb（`known-diff`）と、
ランダムな差分テスト harness/float_query_check.rb（make check の float-query-check）。

## 信頼する基盤

`harness/ast.rb` の `SENDS` に `magnitude`・`nan?`・`abs2`・`to_int`・`next_float`・`prev_float`・`fdiv`・`quo` を足し、
`OPEN_CLASSES` の Float に上のメソッドの名前を足した。
