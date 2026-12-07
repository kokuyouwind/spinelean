# ブロック・proc の外へ抜ける break・return でも途中の呼び出しの変数を戻す

docs/decisions/2026-12-07-unwind-restore.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| `Error.unwinds`・`excFix_eq_ite` | 途中の呼び出しを巻き戻しながら外へ伝わるエラー（例外・`ret`・`brkOut`・`retOut`・`brkProc`・`retProc`・`retHome`）の判定と、`excFix` をその判定で書いた形（`Eval.lean`） |

ほかに足した定理はない。既存の補題・仕様の証明を、評価器の変更に合わせて直した。

## 主張の変更

凍結した主張（`Correct.lean`・`DenoteCorrect` など）は変えていない。`Specs/` の仕様の定理（`checked_sum_call`・`first_square_at_least_spec`・
`int_times_call` など、Ruby のメソッドの結果を言うもの）の主張も変えていない。`scripts/statement-diff.sh` で、型が変わった名前は
下に挙げる補題だけ（55 個）と確かめた。

評価器の定義が変わり、抜けたときの状態が変わったので、次の補題の主張を新しい状態に合わせた。前の主張は新しい評価器では成り立たない。

- `excFix_ret`・`excFix_brkOut`・`excFix_retOut`・`excFix_brkProc`・`excFix_retProc`・`excFix_retHome`: 右辺が `s` から `f s` になった
- `yieldBlkO_cons`: 本体の `break` を `brkOut` にするときに自分では戻さない形になった（外の `excO` が戻す）
- `yieldBlkO_ret`・`callBlockO_retOut`・`callBlockO_brkOut_ne`・`table_proc_call_brk`・`table_proc_call_ret`・`fwdBlk_brk`・`fwdBlk2_brk`・
  `ewiBlk_brkOut`・`wiBody_brk`: 抜けたあとの状態が、呼び出し元の変数と `frames` を戻した状態になった
- 値を順にブロックに渡す約束（`PackStopsW`・`ChunkStopsW`・`ChunkErrStopsW`・`ChunkStopsE`・`PackUntilW`）と、それを使う補題の前提
  （利用者のブロックが `break` で抜けるときの事後条件）: `Q (.brkOut d w) s'` から `∀ E : Env, Q (.brkOut d w) { s' with env := E }` に
  なった。例外で抜ける場合がすでにこの形で、`break` も途中の呼び出しが変数を戻すので同じ形になった。仕様の証明では、事後条件が
  変数を見ないので、そのまま満たせる
- `slice_blk_step`・`cons_blk_step` と例外で抜けてよい `slice_blk_stepE`・`cons_blk_stepE` の結論: 抜けたときの事後条件を、積んだ呼び出し元の変数を外した `frames` について言う形にした
- `Specs/ProcReturnGuard.lean` の途中の補題 `check_call`・`found_call`・`run_check_found`: proc の `return`（`retHome`）で抜けたあとの
  状態が、proc の変数ではなく呼び出し元の状態になった（直した意味論で正しい形）
- `Specs/IntTimes.lean` の中の述語 `Plain`・`StepRel`・`LoopRel`（ファイルの外からは使わない）: 巻き戻すエラーの場合を分けた

## 意味論の範囲

意味論の誤りの修正。ブロックの `break`・`return` と、proc の `return`・`break` が途中のメソッドをまたいで抜けるとき、途中のメソッドの
`ensure` が外のメソッドの変数を読んでいた（`make coverage` で見つけた Spinel のテスト `test/inlined_setjmp_string_alias.rb`）。
`excFix` が巻き戻すエラーすべてで状態を戻すようにし、`callBlockO` が受け止めない `brkOut`・`retOut` でも積んだ変数を戻すようにした。
直したあと、このテストは CRuby・Spinel・意味論で一致する。

テストプログラム `tests/programs/ensure_unwind_break.rb`・`tests/programs/ensure_unwind_proc.rb` を足した（CRuby・Spinel・意味論の出力が一致する）。
