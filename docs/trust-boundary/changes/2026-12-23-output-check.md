# 出力の定理のカーネルの計算を軽くする

docs/decisions/2026-12-23-output-check.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`output_of_outputOk`** | 書き出した文字列を1つずつ比べる計算 `outputOk` が真なら、`runProgram` の stdout と止まった理由は期待したもの（`OutputCheck.lean`） |
| **`outputOk_all`** | `outputOk` が `worstMode` で真なら、どのモードでも真 |
| **`findKey_eq`** | 二分木 `builtinTree` で引く `findKey` は、表 `builtinEnumTable` の先頭から鍵を比べて探すのと同じ（`BuiltinIndex.lean`） |
| `join_eq_of_outMatches` | `outMatches` が真なら、つないだ文字列は期待した文字列と等しい |
| `int64Ok_eq` | 範囲の検査に使う `int64Ok` は `inInt64` と同じ（`Eval.lean`） |
| `check_cruby`・`checkArgs_cruby`・`checkArgs_spinel` | `IntMode.check`・`checkArgs` をモードごとに書いた形（`Eval.lean`） |

`builtinKeys` と `builtinKeys_eq` は、木に置き換えたので消した。

## 主張の変更

凍結した主張と `Specs/*.lean` の主張は変えていない（`scripts/StatementDump.lean`・`statement_diff.rb` で main と照合した）。
主張の書き方が変わったのは内部の補題2つだけ: `BlockRun.eval_int_succ` は整数リテラルの値を `liftE st (evalLit m n)` でなく `(.ok (.int n), st)` と書き、
`findKey_eq` は木を引く `findKey` についての主張になった。どちらも前の主張と同じ内容。

`eval`・`builtinEnumTarget?`・`IntMode.check`・`rescueO`・`RunResult.adjust` などは、定義の書き方だけを変え、前と同じ関数。
`Specs/*.lean` の `program_output` は、主張は同じで、証明を `decide +kernel` から `run_output` に変えた。

## 意味論の範囲

変わらない。

## 信頼する基盤

変わらない。木はマクロが作るが、表と合っていることをカーネルが確かめる。`run_output` は `outputOk … = true` をカーネルに計算させ、
上の定理で元の主張にする。タクティクに誤りがあっても、誤った定理は通らない。使う公理は `propext`・`Classical.choice`・`Quot.sound` だけで、
`native_decide` は使っていない。
