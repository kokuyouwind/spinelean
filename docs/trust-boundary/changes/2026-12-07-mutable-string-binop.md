# 書き換えできる String の `"a" == s` と `s * 3`

docs/decisions/2026-12-07-mutable-string-binop.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`Specs.MutableString.twice_call`** | 中身が `t` の書き換えできる String への `twice(s)`（`s * 2`）は `t ++ t`（`t` の長さ × 2 ≤ 2^30 のとき）を返し、状態を変えない（`tests/programs/mutable_string.rb`） |
| **`Specs.MutableString.same_ab_call`** | `same_ab?(s)`（`"ab" == s`）は中身が `"ab"` かどうかを返し、状態を変えない |
| `Specs.MutableString.program_output` | `mutable_string.rb` 全体の出力（生成。新しい行を含む） |

## 主張の変更

凍結した主張は変えていない。既存の補題のうち、次のものは右辺を変えた、または前提を足した（弱める変更なので PR で承認を待つ）。

| 補題 | 変更 | 理由 |
| --- | --- | --- |
| `binop_str`（RubyMLemmas） | 右辺の `b` を `strDeref st.heap b` にした | `"a" == s` は右辺の書き換えできる String の中身を読む。`b` が `.str`・`.int` などなら `strDeref_*` で元の主張に戻る |
| `binop_r_int`（同） | 左辺の `a` を `strDeref st.heap a` にした | `s * 3` は左辺の中身を読む。同じく `a` が String の参照でなければ元と同じ |
| `binop_run`（同） | 自動で示す前提 `hs : ∀ x, a ≠ .str x` を足した | 左辺が `.str` で右辺が書き換えできる String の場合を除く（`binop_str` を使う） |

使っていた仕様（Fib・Palindrome・Bag・SearchBreak・ClosureCounter・ProcReturnGuard・BlockReturnSearch・PTrace・InsertionSort・FormatPrint ほか）は、
`simp` の集合に `strDeref_int`・`strDeref_str` などを足して通した。`DateJd.g2jd_call` は simp が重くなったので `maxHeartbeats` を上げた。

## 意味論の範囲

`"a" == s`・`"a" != s`・`"a" + s`（左辺が文字列の値）と `s * 3`（右辺が Integer）が書ける。`s + 3` は TypeError、`s == 3` は false
（これまでは意味論の対象外）。`s % x`・`1 == s` などは引き続き対象外。

## 信頼する基盤

変更なし（`harness/ast.rb` は触っていない）。
