# 主張の由来と変更の記録

[信頼の境界](../trust-boundary.md) の「証明済み」の続き。凍結した主張の由来と、段階ごとに意味論の定義を広げたときに
凍結した主張・既存の補題の文面がどう変わったか（変えていないか）。

> この記録は段階115で閉じた（docs/decisions/2026-12-06-conflict-free-layout.md）。以後の変更は [changes/](changes/) に1変更1ファイルで書く。このファイルは `make check` の `layout-check` が変更を止める。

## 凍結した主張の由来

主張は `Correct.lean`（`docs/decisions/2026-11-29-codegen-theorem-statement.md`、
`docs/decisions/2026-11-29-general-recursion-dsl.md`）。`RecFn` の2本と `GenFn` の3本（範囲外の定理を含む）は凍結済み（`docs/decisions/2026-11-29-freeze-gen-theorems.md`）。
統一版の2本（`GenCodegenCorrect` / `GenCodegenExact`）は、この3本を弱めずに含む形で 2026-11-30 に足した（`docs/decisions/2026-11-30-unify-gen-theorems.md`）。
`RecFn` の統一版の2本（`CodegenCorrect` / `CodegenExact`）も同じ形で足した。`RecFn` の範囲条件は、正格版の `InRange` だと
境界の定理が偽になるので、Ruby と同じ評価順の `InRangeLazy` を使う（`docs/decisions/2026-11-30-recfn-lazy-range.md`）。

持ち上げの2本（`LiftMethodCorrect` / `LiftProgramCorrect`）は 2026-11-30 に足した（`docs/decisions/2026-11-30-ruby-lift.md`）。
中身は `GenCodegenCorrect` の言い直しで、既存の主張は変えていない。この2本も凍結済み（2026-11-30 ユーザー承認）。

`DenoteCorrect` / `RunDenoteCorrect` は 2026-11-30 に足した新しい主張（`docs/decisions/2026-11-30-rubym.md`）。既存の主張は変えていない。
`runProgram` の定義に Spinel の昇格の後処理を足したが、`while` を含まないプログラムでは何もしない（`runProgram_of_noWhile`）ので、
凍結済みの主張の意味は変わらない（`docs/decisions/2026-11-30-while.md`）。この2本も凍結済み（2026-11-30 ユーザー承認）。

`GenFn` のモデル（`GenFn.denoteM`）は深さの上限つきの部分関数で、DSL の小さなインタプリタ。
モデルそのものが意図どおりかは、具体的な関数ごとに素朴な Lean の関数との一致を証明して確かめる（今は fib と gcd）。

## 段階ごとの記録

段階2（2026-11-30、`docs/decisions/2026-11-30-string.md`）で `Value` と `Expr` に String の構成子を足した。`Correct.lean` の主張の文面は
変えていないが、全称の主張（`DenoteCorrect` など）はより多くのプログラムについて述べるようになった（強めの方向）。既存の構成子の振る舞いは変えていない。

段階3（2026-11-30、`docs/decisions/2026-11-30-value-object.md`）で `Value`・`Expr`・`TopStmt` に値オブジェクトの構成子を足した。
`Correct.lean` の主張の文面は変えていない（全称の主張は強めの方向）。凍結していない補題 `puts_run` などには「出力する値がオブジェクトでない」前提を足した。

段階4（2026-11-30、`docs/decisions/2026-11-30-heap-array-block.md`）で `Value`・`Expr`・`ClassMember` に構成子を、`St` にヒープを足した。
`Correct.lean` の主張の文面は変えていない（全称の主張は強めの方向）。凍結していない補題 `table_call_pure` などには「ヒープを変えない」前提などを足した。

段階5（2026-11-30、`docs/decisions/2026-11-30-yield.md`）で `Expr` に `yield` を、`St` に呼び出し元の変数を積む `frames` を、`eval` に省略できる引数
（渡されたブロック。省略時 `none`）を足した。`Correct.lean` の主張の文面は変えていない（全称の主張は強めの方向）。凍結していない補題 `table_call` の結論の状態に
`frames := st.frames` が増えた（情報が増える向き）。

段階6（2026-11-30、`docs/decisions/2026-11-30-float.md`）で `Value` に `float`（`Float.Model`）を、`Expr` に Float のリテラルを足した。
`Correct.lean` の主張の文面は変えていない（全称の主張は強めの方向）。既存の構成子の振る舞いは変えていない。

段階7（2026-11-30、`docs/decisions/2026-11-30-block-control.md`）で `Expr` に `block_given?`・`next`・`break`・トップレベルのメソッドへのブロックつきの呼び出しを、
`Error` に `next`・`brk`・`brkOut` を足した。`Correct.lean` の主張の文面は変えていない（全称の主張は強めの方向）。ブロックの本体・組み込みのブロック・while・
`yieldBlkO`・`callBlockO` は新しい合図が来たときだけ振る舞いが変わり、段階6までのプログラムでは同じ。凍結していない補題 `yieldBlkO_cons` の右辺を `handleO` の形に書き直した。

段階8（2026-11-30、`docs/decisions/2026-11-30-proc.md`）で `Expr` に `cvar`・`cassign`・`procLit`・`callProc`・`sendProc` を、`HeapObj` に `cell`・`proc` を、
`MethodDef` に省略できる `blockParam`（既定 `none`）を足した。`Correct.lean` の主張の文面は変えていない（全称の主張は強めの方向）。既存の定義のうち
`invokeO`（名前がメソッド表にも `blockName` にもないときに `procArgName`・`procCallName` を見る）と `dispatchO`（クラス `"Proc"` の参照の `call`）は、
段階7までのプログラムでは作れない名前と値のときだけ振る舞いが変わる。`liftMethod` は `blockParam` を持つメソッドを持ち上げない（`liftMethod_sound` の主張は同じ）。
凍結していない補題 `dispatch_ref`（`HeapLemmas.lean`）に「クラスが `"Proc"` でない」前提を足した（使っている所はない）。

段階9（2026-11-30、`docs/decisions/2026-11-30-float-mod-round.md`）で、これまで `outOfModel` だった Float が絡む `%` と、Float の `round` に Integer を1つ渡す形に
評価器の枝を足した（`floatBinOp` はモードを引数に取るようにした）。`Correct.lean` の主張の文面は変えていない。ほかのプログラムの振る舞いは同じ。

段階10（2026-12-01、`docs/decisions/2026-12-01-logic-case.md`）で `Expr` に `andOp`・`orOp`・`notOp`・`caseWhen` を（`CasePat` は Integer と String のリテラル）足した。
`Correct.lean` の主張の文面は変えていない（全称の主張は強めの方向）。`DenoteProof.lean` に本体の並びについての `eval_of_denote_openList` を相互再帰で足した。
既存の定義の振る舞いは変えていない。

段階11（2026-12-01、`docs/decisions/2026-12-01-range-until.md`）で `Value` に `range`、`Expr` に `range`、`CasePat` に `range` を足した。
`Correct.lean` の主張の文面は変えていない（全称の主張は強めの方向）。`DenoteProof.lean` は `binop` と同じ形の枝を足しただけ。
既存の定義のうち `evalSend`（Range のメソッド）・`blockSendO`（Range の `each`・`map`）・`patsMatch`（`===` を `caseEq` に分けた。Integer と String のリテラルは
これまでどおり `==`）は、これまで `outOfModel` だった Range の場合にだけ枝を足した。ほかのプログラムの振る舞いは同じ。

段階12（2026-12-01、`docs/decisions/2026-12-01-return.md`）で `Expr` に `ret`、`Error` に `ret` を足した。`Correct.lean` の主張の文面は変えていない
（全称の主張は強めの方向）。`DenoteProof.lean` は `brk` と同じ形の枝と、`catchRetO`・`noRetO` を通す補題を足した。既存の定義のうち
`invokeO`・`invokeBlockO`・`invokeProcArgO`（本体の結果に `catchRetO`）、`invokeProcO`（lambda は `catchRetO`、proc は `noRetO`）、`yieldBlkO`（`noRetO`）は、
`Error.ret` が来たときだけ振る舞いが変わる。段階11までのプログラムでは同じ。
凍結していない補題のうち、`table_call_error`（`RubyMLemmas.lean`）と `table_block_call_error`（`BlockCtlLemmas.lean`）に「本体の失敗が `return` でない」前提を
（具体的な例外なら自動で示す既定の引数として）足し、`yieldBlkO_cons`（`YieldLemmas.lean`）の右辺を `noRetO` を通す形にした。
`Specs.SearchBreak.each_below_run`（`Specs/SearchBreak.lean`）は、ブロックが j 回目で止まる失敗に「`return` でない」前提を足した（ブロックの `return` は今は呼び出しの値になるので、
前提がないと主張が偽になる。使っている `index_of` では `brkOut` なので成り立つ）。

段階13（2026-12-01、`docs/decisions/2026-12-01-fuzz-proc-float-floor.md`）で、これまで `outOfModel` だった Float の `floor` / `ceil` に Integer を1つ渡す形に
評価器の枝を足した（`evalSend`）。`Correct.lean` の主張の文面と、凍結していない補題の主張は変えていない。ほかのプログラムの振る舞いは同じ。

段階14（2026-12-01、`docs/decisions/2026-12-01-block-return.md`）で `Error` に `retOut`・`brkProc`・`retProc` を足し、`yield` で呼ばれるブロックと proc の本体の
`return`（段階12の `noRetO` で対象外にしていたもの）と proc の `break`（段階8の `procBreakError`）に意味を与えた。`Correct.lean` の主張の文面は変えていない
（全称の主張は強めの方向）。`DenoteProof.lean` は `retToO`・`homeO` を通す補題を足し、`callProc`・`sendProc` の枝を `homeO` の分だけ延ばした。
既存の定義のうち振る舞いが変わるのは、`yieldBlkO`・`invokeProcO`（`return` と proc の `break`）、`callBlockO`（`retOut`）、`callProc`・`sendProc` の評価
（`&blk` に書いたブロックなら `homeO`）、`RunResult.adjust`（while・ブロック・Proc を含むプログラムで、トップレベルまで来た `ret`・`brkProc`・`retProc` を読み替える
`topError`）。段階13までのプログラムで結果が変わるのは、これまで `outOfModel` だったものだけ。`evalSend` には、これまで `outOfModel` だった Integer の
`floor`・`ceil`・`round`・`truncate`（引数なしと桁数1つ）と Float の `truncate` の枝を足した。
凍結していない補題のうち、`runProgram_of_noWhile`（`Eval.lean`）は主張を変えずに証明を直し、`yieldBlkO_cons`（`YieldLemmas.lean`）は右辺を `noRetO` から
`retToO` を通す形にした（定義を展開した形を言い直しただけ）。

段階15（2026-12-01、`docs/decisions/2026-12-01-do-while-round15.md`）で `Expr` に `doWhile` を足した（評価器は本体を1回評価してから `whileLoop` に進む）。
`denote_correct` などの証明に場合を足しただけで、`Correct.lean` の主張の文面と凍結した主張は変えていない。15 桁以上の `Float#round(n)` は、
これまで `outOfModel` だった CRuby モードの場合に値を与えた（`floatRoundDigits` は `Option` を返さなくなった。Spinel モードは引き続き対象外）。

段階16（2026-12-01、`docs/decisions/2026-12-01-proc-return-home.md`）で `Error` に `retHome`、`HeapObj` に `home`（呼び出しの印）を足し、
段階14・15 では対象外だった「作ったメソッドが動いている間に呼んだ proc の `return`」に意味を与えた。本体に `return` を含む proc を書いたメソッド
（`Expr.hasProcRet`）の呼び出しは印を置き（`withHomeO`）、その印への `retHome` を値にする。`Correct.lean` の主張の文面と凍結した主張は変えていない
（`DenoteProof.lean` は `withHomeO_congr` / `withHomeO_eventually` を足して `invokeO` などの枝を延ばしただけ）。振る舞いが変わるのは、
`invokeO`・`invokeBlockO`・`invokeProcArgO`（`hasProcRet` のメソッドだけ印を置く）、`invokeProcO`（`return` を `procRetErr` にする・lambda の印・Spinel モードの対象外）、
`procEnv`（印を写す）、`topError`（`retProc` は正常終了、`retHome` は LocalJumpError）。段階15までのプログラムで結果が変わるのは、これまで `outOfModel` だったものだけ
（`hasProcRet` でないメソッドの呼び出しはヒープも環境も変えない）。凍結していない補題のうち、メソッドの呼び出しを本体の実行に書き換える補題
（`table_call` / `table_call_pure` / `table_call_error` / `table_call_ret` / `table_block_call(_error)` / `table_proc_call(_brk)` / `table_lambda_call` /
`table_procArg_call(_error)` / `table_call_pure'` / `table_call_ret_pure` / `newObj_of_body(')`）には「本体が `return` を含む proc を書かない」
前提 `hp` を、具体的な本体なら自動で示す既定の引数（`no_proc_ret`）として足した（呼び出し側は変えていない）。`GenProof` / `GenRangeError` の式のレベルの補題には
同じ前提を section の変数 `hmd` として足し、生成したメソッドでは `GenFn.codegen_noProcRet` で示す。

段階18（2026-12-01、`docs/decisions/2026-12-01-map-select-sum.md`）では `Expr`・`HeapObj` は変えず、組み込みのメソッドを足した。
`Correct.lean` の主張の文面と凍結した主張は変えていない（`DenoteProof.lean` は `postBlk_congr` / `hashIterO_congr` / `hashSelO_congr` などを足して枝を延ばした）。
振る舞いが変わるのは、これまで `outOfModel` だったもの（下のメソッド）だけ。`sum` のあふれの検査のため `blockSendO`・`blockDispatchO`・`arraySendO` が整数のモードを引数にとるようになり、
凍結していない補題（`dispatch_array`・`sendBlock_array`・`each_arr_inv` など）の文面がその引数ぶん変わった。

段階19（2026-12-01、`docs/decisions/2026-12-01-count-sort-inject.md`）でも `Expr`・`HeapObj` は変えず、組み込みのメソッドを足した。
`Correct.lean` の主張の文面と凍結した主張は変えていない（`DenoteProof.lean` に `injLoop_congr` / `injectO_congr` などを足して枝を延ばした）。
振る舞いが変わるのは、これまで `outOfModel` だったもの（下のメソッド）だけ。既存の補題の文面は変えていない。

段階29（2026-12-01、`docs/decisions/2026-12-01-p.md`）で `Expr` に `pOut`（`p(...)`）を足した（サブセットへの追加はユーザーが承認済み）。
`Correct.lean` の主張の文面と凍結した主張は変えていない（`DenoteProof.lean` に `eval_pOut`・`denote_pOut` と、帰納法の3か所の場合を `puts` と同じ形で足した）。
振る舞いが変わるのは、これまで `harness/ast.rb` が読まなかった `p` を使うプログラムだけ。既存の補題の文面は変えていない。

段階34（2026-12-01、`docs/decisions/2026-12-01-common-builtins.md`）でも `Expr`・`HeapObj` は変えず、よく使う組み込みのメソッドを足した（サブセットへの追加はユーザーが承認済み）。
`Correct.lean` の主張の文面と凍結した主張は変えていない（評価器と翻訳がどちらも `evalSend`・`arraySendO`・`dispatchO` を呼ぶので、一般の定理はそのまま通った）。
振る舞いが変わるのは、これまで `outOfModel` だったもの（下のメソッド）と、これまで `harness/ast.rb` が読まなかったメソッド名を使うプログラムだけ。
`dispatchO` の String の場合が「配列を作る `split`・`chars` か」で分かれたので、凍結していない補題 `dispatchO_str`・`dispatch_str`・`dispatch_of_noObj` に
前提 `(f = "split") = False`・`(f = "chars") = False` を足した（具体的なメソッド名なら `simp` か既定の引数が自動で示す）。

段階35（2026-12-02、`docs/decisions/2026-12-02-block-builtins.md`）でも `Expr`・`HeapObj` は変えず、ブロックつきの組み込みのメソッド `upto`・`downto`・`each_char`・`each_slice` を
`blockSendO` に足した（サブセットへの追加はユーザーが承認済み）。`Correct.lean` の主張の文面と凍結した主張は変えていない（評価器と翻訳がどちらも `blockSendO` を呼ぶので、
`DenoteProof.lean` には `blockSendO_congr`・`blockSendO_eventually` の `each_slice` の場合のための補題を足しただけ）。振る舞いが変わるのは、これまで `outOfModel` だったものと、
これまで `harness/ast.rb` が読まなかったブロックつきの呼び出しを使うプログラムだけ。

段階38（2026-12-02、`docs/decisions/2026-12-02-symbol-const-masgn.md`）で `Expr` に `sym`・`const`・`constSet`・`masgn`、`Value` に `sym`、`HeapObj` に `const`、
`CasePat` に `sym` を足した（L1 の機能追加はユーザーが承認済み）。`Correct.lean` の主張の文面と凍結した主張は変えていない（`DenoteProof.lean` に `eval_constSet`・`eval_masgn`・
`denote_*` と帰納法の場合を足した）。`Value` の場合が増えたので、凍結していない補題 `truthy_eq_false_iff` の証明に Symbol の場合を足した（主張は同じ）。
振る舞いが変わるのは、これまで `harness/ast.rb` が読まなかった Symbol・定数・多重代入を使うプログラムと、`Hash` のキーに Symbol を使うプログラムだけ。

段階39（2026-12-02、`docs/decisions/2026-12-02-raise-rescue-defaults.md`）で `Expr` に `isA`・`raiseC`・`raiseV`・`rescue`・`ensure`、`Value` に `exc`、
`MethodDef` に `defaults`、`RescueArm` を足した（L1 の機能追加はユーザーが承認済み）。`Correct.lean` の主張の文面と凍結した主張は変えていない。
例外で呼び出しを抜けるときに呼び出した側の変数を戻すようにしたので、凍結していない補題 `table_call_error`・`table_procArg_call_error`・`table_call_home`・
`yieldBlkO_cons` の結論の状態を `excFix ...` の形に変えた（Ruby の例外 `.exc` のときだけ変数とフレームを戻す。ほかの失敗では同じ）。
`Specs/IntTimes.lean` は補題の中の関係に例外の場合を足して、主張はそのまま通した。`Specs/*.lean` の主張は変えていない。
振る舞いが変わるのは、これまで `harness/ast.rb` が読まなかった形を使うプログラムだけ（例外を捕まえないプログラムでは、抜けたあとの変数を誰も読まない）。

段階40（2026-12-02、`docs/decisions/2026-12-02-open-class-inherit.md`）で `ClassDef` に `parent`、`HeapObj` に `cls` を足し、Integer・Float・String の値への
呼び出し（`dispatchO`）を、組み込みのメソッドの名前でなければ開いたクラスに足したメソッドを呼ぶ形（`primSendO`）にした（範囲はユーザーが承認済み）。
`Correct.lean` の主張の文面と凍結した主張は変えていない（`DenoteProof.lean` の `dispatchO_congr`・`dispatchO_eventually` に場合を足した）。
凍結していない補題 `dispatch_int`・`dispatch_str`・`dispatch_float`・`dispatchO_int`・`dispatchO_str`・`dispatch_of_noObj` に「組み込みのメソッドの名前」の前提を、
`dispatch_ref` に `%alloc` でない前提を足した（具体的な名前なら自動で示す既定の引数）。`isAM_run` の値は `isAVH st.heap` になった。`Specs/*.lean` の主張は変えていない。
振る舞いが変わるのは、組み込みのクラスを開く形・継承を使うプログラムと、意味論にない組み込みのメソッドを呼ぶプログラム（対象外のメッセージが変わるだけ）。

段階41（2026-12-02、`docs/decisions/2026-12-02-struct-retry.md`）で `Expr` に `rescueEx`・`retry`、`Error` に `retry`、`HeapObj` に `strct`、`ClassDef` に `struct`、
`MethodDef` に `arityMsg` を足し、二項演算の評価を `binopO`（Struct の `==` がヒープを見る）にした（範囲は決定カードの推奨案。L1 の機能追加）。
`Correct.lean` の主張の文面と凍結した主張は変えていない（`DenoteProof.lean` に `rescueEx`・`retry` の場合と `eval_of_rescueLoop` を足し、`binop` の場合を `binopO` に直した）。
凍結していない補題 `binop_run` に「左辺がヒープの値でない」前提を足し、`inspectTop_of_scalar`・`isAVH_reserved`・`countEqE_ints`・`countEqE_strs`・`topStep_of_binop` に
Struct でない前提やヒープの引数を足した（具体的な値なら自動で示す）。`Specs/*.lean` の主張は変えていない（証明の simp の集合だけを直した）。
振る舞いが変わるのは、`else`・`retry`・Struct を使うプログラムと、ヒープの値どうしの `==`（ふつうのクラスのオブジェクトは、これまでどおり番地で比べる）だけ。

段階42（2026-12-02、`docs/decisions/2026-12-02-data-module.md`）で `ClassDef` に `data`・`isModule`・`includes`、`HeapObj` に `dataC`・`incl` を足し、
Data のクラス（`dataMethods`）・モジュールの定義と include（`ClassDef.inclMethods`・祖先の `withIncl`）・Struct の `to_h`・`members`・`each` を入れた
（範囲は決定カードの推奨案。L1 の機能追加）。`Correct.lean` の主張の文面と凍結した主張は変えていない（証明も直していない）。
凍結していない補題 `isAVH_reserved` の既定の引数に「Data でない」を足した（具体的なクラス名なら自動で示す）。`Specs/*.lean` の主張と証明は変えていない。
振る舞いが変わるのは、Data・module・include と Struct の `to_h`・`members`・`each` を使うプログラムだけ（それまでは `harness/ast.rb` が読まないか、
意味論の対象外だった）。

段階43（2026-12-02、`docs/decisions/2026-12-02-module-comparable.md`）で `ClassDef` に `smethods`（モジュールの関数）、`Expr` に `opCall`
（比べる演算子を、左が Comparable を include したクラスのオブジェクトならそのメソッドに送る二項演算。`binopD`）を足し、モジュールの関数・
`M::K`・`include Comparable`（`comparableMethods`。CRuby の compar.c と同じ手順の本体）・組み込みの `<=>`（`spaceship`。`primSendO` で扱う）を入れた。
`Correct.lean` の主張の文面と凍結した主張は変えていない。証明は `DenoteProof.lean` に `opCall` の場合と `primSendO` の `<=>` の分岐を足しただけ。
凍結していない補題 `isAVH_reserved` の既定の引数に「Comparable でない」を、`dispatch_int_open`・`dispatch_bool`・`dispatch_nil`・`dispatch_range` に
「メソッド名が `<=>` でない」（既定の引数で自動で示す）を足した。`Specs/*.lean` の主張は変えていない（`EnumStats` の証明で `hf` を1つ明示した）。
`binop` の評価は変えていないので、実証「Integer#times の裏づけ」の `tame` の前提も変わらない。振る舞いが変わるのは、モジュールの関数・`M::K`・
`include Comparable`・`<=>` を使うプログラムだけ（それまでは `harness/ast.rb` が読まなかった）。

段階44（2026-12-02、`docs/decisions/2026-12-02-enumerable.md`）で、`include Enumerable`（`enumerableMethods`。CRuby の enum.c と同じ手順の本体を
意味論の式で書き、`self.each { |%x| ... }` で要素を受け取る）を入れた。`Expr`・`ClassDef` の構成子は増やしていない。メソッド表に足すもの
（`ClassDef.inclMethods`）とクラスの定義の条件（`ClassDef.enumerableOk`・`Expr.yieldsOk`）を変えただけで、`Correct.lean` の主張の文面・凍結した主張・
`DenoteProof.lean` は変えていない。振る舞いが変わるのは `include Enumerable` を書いたプログラムだけ（それまでは `harness/ast.rb` が読まなかった）。

段階45（2026-12-02、`docs/decisions/2026-12-02-enum-more.md`）で、残りの Enumerable（`enumMoreMethods`: `min_by`・`max_by`・`sort_by`・`group_by`・
`tally`・`uniq`・`to_h`・`each_slice`・`each_cons`・`flat_map`・`reverse_each`）と、Array・Range の `each_with_object`、Range・Integer の `step`
（`blockSendO` の `memoBlk`・`stepO`）、配列の内部のメソッド `%sort_by`（`sortByKeys`。Ruby からは呼べない名前）を入れた。`Expr`・`ClassDef` の構成子は
増やしていない。`Correct.lean` の主張の文面と凍結した主張は変えていない（`DenoteProof.lean` の `blockSendO_congr`・`blockSendO_eventually` に場合を足した）。
振る舞いが変わるのは、`include Enumerable` で新しいメソッドを使うプログラムと、`each_with_object`・`step` をブロックつきで呼ぶプログラムだけ
（それまでは `harness/ast.rb` が読まなかった）。

段階46（2026-12-02、`docs/decisions/2026-12-02-builtin-enum.md`）で、組み込みの Array・Range・Hash の Enumerable のメソッドを入れた。
意味論は、段階44・45 の Enumerable の本体をクラス名を `Array`・`Range`・`Hash` にして使う（`builtinEnumTable`。`invokeO` がメソッド表になければここから探す）。
組み込みのメソッドが扱わない名前（`enumFallback`）だけを本体に渡す（`dispatchO`・`blockDispatchO`）。Hash の本体は内部のメソッド `%each_assoc`
（`hashAssocBlk`。組の配列を1つ渡す。Ruby からは呼べない名前）を呼ぶ。`Expr`・`ClassDef` の構成子は増やしていない。`Correct.lean` の主張の文面と
凍結した主張は変えていない（`DenoteProof.lean` に `invokeDefO`・`invokeBuiltinO`・`hashAssocBlk` の補題と、`dispatchO`・`blockDispatchO` の新しい場合を足した）。
どの名前を本体に渡すか（CRuby の Array・Range・Hash が自分で定義していて挙動が違うものを除く）は、CRuby の `instance_method(m).owner` と
差分テストで決めたもので、意味論の定義の一部（証明の外の判断）。振る舞いが変わるのは、組み込みの値でそれらの名前を呼ぶプログラムだけ
（それまでは `harness/ast.rb` が読まなかったか、意味論の対象外だった）。

段階47（2026-12-02、`docs/decisions/2026-12-02-float-step.md`・`docs/decisions/2026-12-02-zip-minmax.md`）で、Float の `step`、`zip`・`minmax`・`minmax_by`、
ブロックの引数の入れ子の分解を入れた。Float の `step` は `blockSendO` の新しい場合（`fstepO`）で、CRuby の `ruby_float_step_size`・`ruby_float_step` を
倍精度の演算のまま写した `floatStepSize`・`floatStepAt`（意味論の定義の一部。CRuby・Spinel との一致は `harness/float_step_check.rb` の差分テストで確かめる）。
`zip`・`minmax`・`minmax_by` は段階44〜46 と同じく意味論の式で書いたメソッドの本体（Array#zip は引数を写す、Enumerable#zip は写さない、の違いを含む）。
**ブロックの引数の入れ子の分解 `|(k, v), memo|` は `harness/ast.rb` の読み替え**（その位置の引数を `%d<i>` で受け取り、本体の前に多重代入
`k, v = %d<i>` を置く）で、信頼する基盤に入る。`Expr`・`ClassDef` の構成子は増やしていない。`Correct.lean` の主張の文面と凍結した主張は変えていない
（`DenoteProof.lean` の `blockSendO_congr`・`blockSendO_eventually` に `fstepO` の場合を足した）。

段階48（2026-12-03、`docs/decisions/2026-12-03-block-splat.md`）で、引数が2つ以上の組み込みのブロックが配列を1つ受け取って分解する形、
`chunk_while`・`slice_when`、要素がどれも String の配列の `min`・`max`・`sort`（`minmax` はそれを使う）を入れた。ブロックの分解は `blockO` の
新しい場合で、`yield` で呼ばれるブロックと同じ `yieldArgs` を使う。`chunk_while`・`slice_when` は意味論の式で書いたメソッドの本体（内部の名前
`%chunk_while`・`%slice_when`）で、**`x.chunk_while { ... }.to_a` を `x.%chunk_while { ... }` に読むのは `harness/ast.rb` の読み替え**
（CRuby では Enumerator を作って `to_a` で回すが、すぐに全部を回すのでブロックを呼ぶ順は同じ。ブロックの `break`・`return` は読まない）で、
信頼する基盤に入る。`Expr`・`ClassDef` の構成子は増やしていない。`Correct.lean` の主張の文面と凍結した主張は変えていない
（`DenoteProof.lean` の `blockO_congr`・`blockO_eventually` に新しい場合を足した）。

段階49（2026-12-03、`docs/decisions/2026-12-03-format-print.md`）で、`print`（`Expr.printOut`。新しい構成子）と `format`・`sprintf`・`printf`・
`String#%`（`formatE`。書式の読み方と並べ方は `FormatOps.lean`）を入れた。**状態の `out` を「行の列」から「書き出した文字列の列」に変えた**
（`print` が改行なしで書くため。`St.stdout` は改行を足さずにつなげるだけになり、`putsO`・`pO` が1行ごとに改行つきの文字列を書く）。
`Correct.lean` の主張の文面と凍結した主張（`DenoteCorrect`・`RunDenoteCorrect`）は変えていない（`DenoteProof.lean` に `printOut` の場合を足した）。
凍結していない補題のうち `out` の形を述べるもの（`putsO_of_noObj`・`puts_run`・`puts_arr_run`・`pM_run`・`pM_one_run`・`pM_int_run`・`pM_str_run`・
`pM_many_run`・`outputLines`・`denoteTop_calls`・`denoteTop_callsE`・`GenFn.puts_call_evals`・`GenFn.runTop_calls`・`Specs/*` の `out` の式）は、
同じ出力を新しい形で書き直した（前提は足していない。stdout として同じ文字列を述べる）。**`format(fmt, a, ...)` を `fmt.%format(a, ...)` に、
`printf(fmt, ...)` を `print(fmt.%format(...))` に、文字列のリテラル `% 配列のリテラル` を `%format` の呼び出しに読むのは `harness/ast.rb` の読み替え**で、
信頼する基盤に入る（評価の順は同じ。配列を作らないことだけが違い、配列の割り当ては観測できない）。`%f` の数字は CRuby の `BSD__dtoa`（モード3）の
倍精度の近道を `Float.Model` でそのまま写したもの（`dtoaQuick`。ちょうど半分に近い値を偶数に寄せる）で、意味論の定義の一部。CRuby・Spinel との一致は
`harness/format_check.rb` の差分テストで確かめる。振る舞いが変わるのは、`print`・`format` などを使うプログラムと、`String#%` を使うプログラムだけ
（それまでは `harness/ast.rb` が読まなかったか、意味論の対象外だった）。

段階50（2026-12-03、`docs/decisions/2026-12-03-enumerator-chunk.md`）で、Enumerator（ブロックが要る組み込みのメソッドをブロックなしで呼んだ形と
`with_index`）、`chunk`、Integer と Float の混ざった配列の `min`・`max`・`sort` を入れた。Enumerator はヒープのオブジェクト（クラス `Enumerator`）で、
メソッドは段階46 の組み込みのクラスの Enumerable の本体と同じ表（`builtinEnumTable`）に意味論の式で書いた（`each` は覚えたメソッドにブロックを渡して呼ぶ。
Enumerable の本体は値をまとめて渡す `%each_pack` を呼ぶ）。新しい評価の規則と `Expr`・`ClassDef` の構成子は足していない。`Correct.lean` の主張の文面と
凍結した主張は変えていない。Integer の `times`・`upto`・`downto` と String の `each_char` は、ブロックなしの呼び出しが表の本体に届くように
組み込みのメソッドの名前の表から外した（開いたクラスで定義させないのは今までどおり。`isReservedOpen`）。**`x.chunk { ... }.to_a` を
`x.%chunk { ... }` に読むのは `harness/ast.rb` の読み替え**（段階48 の `chunk_while` と同じ）で、信頼する基盤に入る。振る舞いが変わるのは、
ブロックなしの `each`・`map`・`times` などと `with_index`・`chunk` を使うプログラムと、Integer と Float の混ざった配列の `min`・`max`・`sort` を使う
プログラムだけ（それまでは意味論の対象外か、`harness/ast.rb` が読まなかった）。

段階51（2026-12-03、`docs/decisions/2026-12-03-enumerator-next.md`）で、Enumerator の外部イテレータ `next`・`peek`・`rewind` と、ブロックつきの
`Kernel#loop` を入れた。どちらも段階50 と同じく `builtinEnumTable` に意味論の式で書いた（`next` は `%each_pack` を最初から回し直して `@%pos` 番目で
`break` する。`loop` は `rescue StopIteration` の中で `while true` と `yield` を回す内部のトップレベルのメソッド `%loop`・`%loop_v`）。新しい評価の規則と
`Expr`・`Value`・`Error` の構成子は足していない。`Correct.lean` の主張の文面と凍結した主張は変えていない。**回し直しが CRuby の Fiber と同じ値になること**
（回す本体が組み込みのメソッドだけで副作用がなく、配列の `each` 系は「i 番目に渡すのはそのときの配列の i 番目」であること）は証明ではなく、
CRuby の array.c・enumerator.c の手順の読みと差分テスト（`next` のあいだの配列の書き換え・`peek` のあとの書き換え・終わったあとの配列の伸びを含む）
による。食い違いうる Hash の Enumerator と配列の `each_slice`・`each_cons` の Enumerator の `next` は意味論の対象外にした。
**`loop { ... }` を `%loop`（値を使わない位置）・`%loop_v`（値を使う位置）のブロックつきの呼び出しに読むのは `harness/ast.rb` の読み替え**で、
信頼する基盤に入る（段階51 では意味論の例外が StopIteration#result を持たず、値を使う位置の `loop` が StopIteration で終わると意味論の対象外だった。段階56 で result を持たせた）。
振る舞いが変わるのは、`next`・`peek`・`rewind` と `loop` を使うプログラムだけ（それまでは `harness/ast.rb` が読まなかった）。

段階52（2026-12-03、`docs/decisions/2026-12-03-enumerator-next-spec.md`）で、段階51 の外部イテレータの一般の仕様を証明した
（`EnumNextLemmas.lean`）。意味論・`harness/ast.rb`・凍結した主張は変えていない。`next` が配列の `i` 番目を返して位置を進めること
（`arr_enum_next`）・最後まで回ると StopIteration（`arr_enum_next_end`）・ブロックなしの `each` が位置 0 の Enumerator を作ること（`arr_each_enumr`）・
`loop` が StopIteration で止まること（`loop_stops`）は、どれも**意味論の定義についての証明**で、意味論の手順（回し直し）が CRuby の Fiber と
同じ値になることは段階51 と同じく差分テストによる。信頼する基盤は増えも減りもしていない。

段階53（2026-12-03、`docs/decisions/2026-12-03-enumerator-peek-range.md`）で、`next`・`peek`・`rewind` の一般の仕様を、覚えたメソッドによらない形
（`%each_pack` が渡す値の列 `PackSeq` と `%next_ok` の検査 `NextOkNil` を前提にした形）で証明し、配列と Range の Enumerator に当てはめた
（`EnumPeekLemmas.lean`）。意味論・`harness/ast.rb`・凍結した主張は変えていない。どれも**意味論の定義についての証明**で、信頼する基盤は増えも減りもしていない。

段階54（2026-12-03、`docs/decisions/2026-12-03-enumerator-int-str.md`）で、Integer・String の Enumerator（`times`・`upto`・`downto`・`each_char`）が
段階53 の一般の仕様の前提を満たすこと（`EnumPrimLemmas.lean`）と、組み込みの Array の `find`・`any?` の一般の仕様（`ArrFindLemmas.lean`）を証明した。
意味論・`harness/ast.rb`・凍結した主張は変えていない。どれも**意味論の定義についての証明**で、信頼する基盤は増えも減りもしていない。

段階55（2026-12-03、`docs/decisions/2026-12-03-enumerator-with-index.md`）で、ヒープが伸びてよい形の `next`・`peek` の一般の仕様
（`PackSeqR`）と、`with_index` で重ねた Enumerator がその前提を満たすこと（`WithIndexLemmas.lean`）を証明した。意味論・`harness/ast.rb`・凍結した主張は
変えていない。どれも**意味論の定義についての証明**で、信頼する基盤は増えも減りもしていない。

段階56（2026-12-03、`docs/decisions/2026-12-03-stop-iteration-result.md`）で、意味論の例外 `Error.exc`・`Value.exc` に3つ目の値 result（既定値 nil）を
持たせ、Enumerator の `next`・`peek` が上げる StopIteration の result（回したメソッドの戻り値）と、値を使う位置の `loop`（`%loop_v`）が
その result を返すことを入れた。凍結した `Correct.lean` の文面は既定値で今までどおり型が通り、意味も変わらない（result が nil の例外）。
新しい評価の規則と `Expr` の構成子は足していない（内部の String のメソッド `%stop_iteration` と例外の値の `result`・`%result` を `evalSendMore` に足した）。
`harness/ast.rb` は `result` を Enumerator 系の呼び出しとして読む1行を足しただけで、信頼する基盤は増えも減りもしていない。
振る舞いが変わるのは、値を使う位置の `loop` が StopIteration で終わるプログラム（それまでは意味論の対象外）と、例外の値の `result` を使うプログラムだけ。

段階57（2026-12-03、`docs/decisions/2026-12-03-range-hash-find.md`）で、組み込みの Range・Hash の `find`・`any?` の一般の仕様
（`RangeHashFindLemmas.lean`）を証明した。意味論・`harness/ast.rb`・凍結した主張は変えていない。どれも**意味論の定義についての証明**で、
信頼する基盤は増えも減りもしていない。

段階58（2026-12-03、`docs/decisions/2026-12-03-all-none-find-index.md`）で、`all?`・`none?`・`find_index` の一般の仕様
（`PredIndexLemmas.lean`）を証明した。意味論・`harness/ast.rb`・凍結した主張は変えていない。どれも**意味論の定義についての証明**で、
信頼する基盤は増えも減りもしていない。

段階59（2026-12-03、`docs/decisions/2026-12-03-each-with-index-enumerator.md`）で、ブロックなしの `each_with_index` の Enumerator が
`next`・`peek` の一般の仕様の前提を満たすこと（`EwiEnumLemmas.lean`）と、値を渡す `find_index(obj)` の一般の仕様（`FindIndexValLemmas.lean`）を
証明した。意味論・`harness/ast.rb`・凍結した主張は変えていない。どれも**意味論の定義についての証明**で、信頼する基盤は増えも減りもしていない。

段階60（2026-12-03、`docs/decisions/2026-12-03-chunk-each.md`）で、`.to_a` をすぐにつけない `x.chunk { ... }`・`chunk_while`・`slice_when` を入れた。
**`x.chunk { |e| ... }` を、ブロックを Proc にした `x.%chunk_e(proc { |e| ... })` に読むのは `harness/ast.rb` の読み替え**で、信頼する基盤に入る
（CRuby がブロックを Proc にして覚えた Enumerator を返すことに合わせた。`.to_a` をすぐにつける形は段階48・50 の読み替えのまま）。
意味論には、内部のメソッド `%chunk_e`・`%chunk_y`・`%chunk_p` など（意味論の式で書いた本体）と、Enumerator が覚えるメソッドの名前 `%chunk_y` などを足した。
新しい評価の規則と `Expr` の構成子は足していない。外部イテレータ（`next`・`peek`）は、覚えた Proc を何度も呼ぶので意味論の対象外にした。
振る舞いが変わるのは、`.to_a` をすぐにつけない `chunk`・`chunk_while`・`slice_when` を使うプログラムだけ（それまでは `harness/ast.rb` が読まなかった）。
`ChunkEachLemmas.lean` の証明は**意味論の定義についての証明**。

段階62（2026-12-03、`docs/decisions/2026-12-03-slice-runs-contents.md`）で、`slice_when`・`chunk_while` の区切りの中身の性質（`SliceRunLemmas.lean`）と、
それを使う `longest_ascending` の仕様を証明した。意味論・`harness/ast.rb`・凍結した主張は変えていない。どれも**意味論の定義についての証明**で、
信頼する基盤は増えも減りもしていない。

段階63（2026-12-03、`docs/decisions/2026-12-03-chunk-map.md`）で、ブロックを覚える `chunk` の Enumerator の `map` の一般の仕様
（`ChunkMapLemmas.lean`）と、ブロックがヒープの決まった番地を書き換えてよい形 `ChunkYieldsW` を証明した。意味論・`harness/ast.rb`・凍結した主張は
変えていない。どれも**意味論の定義についての証明**で、信頼する基盤は増えも減りもしていない。

段階64（2026-12-03、`docs/decisions/2026-12-03-enumr-select.md`）で、Enumerator の `to_a`・`select`・`reject` の一般の仕様
（`EnumrSelectLemmas.lean`）と、chunk の Enumerator が渡す配列が新しい番地にあること（`runRF`）を証明した。意味論・`harness/ast.rb`・凍結した主張は
変えていない。どれも**意味論の定義についての証明**で、信頼する基盤は増えも減りもしていない。

段階65（2026-12-03、`docs/decisions/2026-12-03-slice-map.md`）で、`chunk_while`・`slice_when` の Enumerator の `map`・`select`・`reject`・`to_a` と、
Enumerator の `filter_map` の一般の仕様（`SliceMapLemmas.lean`）を証明した。意味論・`harness/ast.rb`・凍結した主張は変えていない。
どれも**意味論の定義についての証明**で、信頼する基盤は増えも減りもしていない。

段階66（2026-12-03、`docs/decisions/2026-12-03-enumr-partition.md`）で、Enumerator の `partition`・`take_while` の一般の仕様
（`PartitionLemmas.lean`）を証明した。意味論・`harness/ast.rb`・凍結した主張は変えていない。どれも**意味論の定義についての証明**で、
信頼する基盤は増えも減りもしていない。

段階68（2026-12-03、`docs/decisions/2026-12-03-drop-while.md`）で、意味論に Enumerable の `drop_while`（`include Enumerable` したクラス・
組み込みの Range と Hash・Enumerator）と、組み込みの Array の自分の `take_while`・`drop_while`（最後に配列から切り出す内部のメソッド
`%take`・`%drop`）を足し、`harness/ast.rb` の `ENUMERABLE_METHODS` に `drop_while` を足した。意味論の定義が増えただけで、どれも
CRuby・Spinel との差分テスト（`tests/programs/drop_while.rb`・`spinel_bug_array_take_while_live.rb`）で確かめている。
`ENUMERABLE_METHODS` は信頼する基盤の `harness/ast.rb` の一部なので、読み替えの対象の名前が1つ増えた（読み方は変わらない）。
一般の仕様（`DropWhileLemmas.lean`）はどれも**意味論の定義についての証明**で、凍結した主張は変えていない。

段階69（2026-12-03、`docs/decisions/2026-12-03-chunk-take-while.md`）で、`chunk`・`chunk_while`・`slice_when` の Enumerator の `take_while` と
区切りの極大性（両どなりで切れている形）の補題（`ChunkTakeWhileLemmas.lean`）を証明した。意味論・`harness/ast.rb`・凍結した主張は変えていない。
どれも**意味論の定義についての証明**で、信頼する基盤は増えも減りもしていない。

段階70（2026-12-03、`docs/decisions/2026-12-03-chunk-keys.md`）で、`chunk` のキーに Symbol と特別な値（nil・`:_separator`・`:_alone`）を許す一般の仕様
（`ChunkKeyLemmas.lean`）を証明した。意味論・`harness/ast.rb`・凍結した主張は変えていない。どれも**意味論の定義についての証明**で、
信頼する基盤は増えも減りもしていない。

段階71（2026-12-03、`docs/decisions/2026-12-03-range-hash-while.md`）で、組み込みの Range・Hash の `take_while`・`drop_while` と Range の
`find_index(obj)` の一般の仕様（`RangeHashWhileLemmas.lean`）を証明した。意味論・`harness/ast.rb`・凍結した主張は変えていない。どれも
**意味論の定義についての証明**で、信頼する基盤は増えも減りもしていない。

段階72（2026-12-03、`docs/decisions/2026-12-03-chunk-key-while.md`）で、キーが Symbol・nil・`:_separator`・`:_alone` の `chunk` の Enumerator の
`partition`・`drop_while`・`take_while` の一般の仕様（`ChunkKeyWhileLemmas.lean`）を証明した。意味論・`harness/ast.rb`・凍結した主張は変えていない。
どれも**意味論の定義についての証明**で、信頼する基盤は増えも減りもしていない。

段階73（2026-12-03、`docs/decisions/2026-12-03-chunk-reserved-key.md`）で、`chunk` のキーが `_` で始まるほかの Symbol のときの
RuntimeError の一般の仕様（`ChunkReservedLemmas.lean`）を証明した。意味論・`harness/ast.rb`・凍結した主張は変えていない。
どれも**意味論の定義についての証明**で、信頼する基盤は増えも減りもしていない。

段階74（2026-12-03、`docs/decisions/2026-12-03-chunk-key-index.md`）で、Enumerator の `each_with_index` の一般の仕様、キーつき `chunk` の
`each_with_index`・`filter_map`、予約された Symbol のキーの例外の `to_a`・`select`・`filter_map`・`partition`（`ChunkKeyIndexLemmas.lean`）を証明した。
意味論・`harness/ast.rb`・凍結した主張は変えていない。どれも**意味論の定義についての証明**で、信頼する基盤は増えも減りもしていない。

段階75（2026-12-03、`docs/decisions/2026-12-03-array-eq.md`）で、意味論の `eqH` に `Array#==`（別の番地の配列どうしを要素で比べる）を足し、
その性質と Hash の `find_index(obj)` の一般の仕様（`ArrayEqLemmas.lean`）を証明した。意味論の定義は変わったが、正しさの根拠は
これまでどおり CRuby・Spinel との差分テスト（`tests/programs/` 全体と `array_eq.rb`）で、信頼する基盤は増えも減りもしていない。
`harness/ast.rb` と凍結した主張は変えていない。

段階76（2026-12-03、`docs/decisions/2026-12-03-hash-eq.md`・`docs/decisions/2026-12-03-chunk-err-more.md`）で、意味論の `eqH` に
`Hash#==`（別の番地の Hash どうしを組で比べる。既定値は比べない）を足し、その性質（`HashEqLemmas.lean`）と、予約された Symbol の
キーの例外の `reject`・`each_with_index`・`take_while`・`drop_while`、`chunk_while`・`slice_when` の `each_with_index`
（`ChunkErrMoreLemmas.lean`）を証明した。意味論の定義は変わったが、正しさの根拠はこれまでどおり CRuby・Spinel との差分テスト
（`tests/programs/` 全体と `hash_eq.rb`）で、信頼する基盤は増えも減りもしていない。`harness/ast.rb` と凍結した主張は変えていない。

段階77（2026-12-03、`docs/decisions/2026-12-03-array-index-delete-uniq.md`）で、意味論に Array#index・Array#delete（ブロックつきも）・
ブロックつきの Array#uniq（要素が1つ以下ならブロックを呼ばない）・配列どうしの `-` を足し、その一般の仕様（`ArrayIndexLemmas.lean`）を
証明した。意味論の定義は変わったが、正しさの根拠はこれまでどおり CRuby・Spinel との差分テスト（`tests/programs/` 全体と
`array_index_delete.rb`）で、信頼する基盤は増えも減りもしていない。`harness/ast.rb`（信頼する基盤）は、`index` とブロックつきの
`delete` を Enumerable のメソッドと同じ呼び出しとして読むように名前の一覧を足しただけで、読み方の形は変えていない。凍結した主張は変えていない。

2026-12-04 の組み直し（`docs/decisions/2026-12-04-yield-protocol.md`）で、段階60〜78 の `chunk`・`chunk_while`・`slice_when` の Enumerator の
補題のファイルを、約束ごと（`YieldProtocol.lean`）・区切りのモデル（`ChunkModel.lean`・`SliceModel.lean`）・区切りの中身の性質
（`ChunkRunLemmas.lean`・`SliceRunLemmas.lean`）・中心の繰り返し（`ChunkPLemmas.lean`）・受け渡しの段（`ChunkEachLemmas.lean`・
`SliceEachLemmas.lean`）に分け直し、39 本の定理の証明を書き直した（37 本はいちばん一般の形の系に、`%chunk_p` の中心の 2 本は
要素1つぶんの補題 `chunk_p_step` を使う形に）。前からある定理の名前と主張は変えていない（組み直す前と後の両方をビルドして、
全定数の型と定義の値を機械で比べた。道具は `scripts/statement-diff.sh` として残した）。意味論・`harness/ast.rb`・凍結した主張は
変えておらず、信頼する基盤は増えも減りもしていない。

2026-12-04 にトップレベルの `def` の名前の検査を意味論に入れた（`docs/decisions/2026-12-04-top-def-names.md`。ユーザー承認済みの、凍結した主張を弱める変更）。
`runTop`・`denoteTop` は名前が `topDefOk`（`topReservedNames` にないメソッド名）でない `def` を意味論の対象外にし、整形式 `GenFn.WF`・`RecFn.WF` に
「関数の名前が `topNameOk`」を足した。`Correct.lean` の主張の文面は変えていないが、`RecFn`・`GenFn` のコード生成の主張と持ち上げの主張は
`WF` を通して対象の関数が減る（弱める方向）。`DenoteCorrect`・`RunDenoteCorrect` は両側に同じ検査を足したので変わらない。
凍結していない補題 `denoteTop_defn`・`denoteTop_defs` に名前の前提を、`callsProgram_correct`・`callProgram_correct`・`callsProgramE_correct` に
既定の証明 `by decide +kernel` つきの前提を足した。あわせて `invokeO` のメソッド表で見つけたときの枝を `invokeDefO` の呼び出しにした（意味は同じ）。

段階86（2026-12-05、`docs/decisions/2026-12-05-endless-take-chunk-raise.md`）で、凍結していない補題をいくつか一般化した。意味論・`harness/ast.rb`・
凍結した主張は変えていない。`enumr_take_while_endW` は結論に3つ目の終わり方（`PackUntilW` の形）を足した（既存の2つの結論は同じ。
強める変更）。`enumr_first_untilW`・`enumr_aseq_inf_first` は `take` も含む `enumr_take_untilW`・`enumr_aseq_inf_take` の系に、
段階73・74 の `arr_chunk_p_errStopsK`・`arr_chunk_y_errStopsK`・`enumr_chunk_pack_errStopsK(F)`・`enumr_chunk_each_errStopsK`・
`enumr_chunk_pack_errKF`・`enumr_chunk_map_errK` は、例外を `ChunkStop` で一般にした `*G` 版の系にした。どれも名前と主張は変えていない
（`scripts/statement-diff.sh` で照合）。

段階87（2026-12-05、`docs/decisions/2026-12-05-chunk-raise-more.md`）で、段階74・76・78 の `enumr_chunk_to_a_errK`・`enumr_chunk_select_errK`・
`enumr_chunk_filter_map_errK`・`enumr_chunk_partition_errK`・`enumr_chunk_reject_errK`・`enumr_chunk_each_with_index_errK`・
`enumr_chunk_take_while_errK`・`enumr_chunk_drop_while_errK`・`enumr_chunk_take_while_errStopsK`・`enumr_chunk_pack_errK` を、例外を `ChunkStop` で
一般にした `*G` 版の系にした。名前と主張は変えていない（`scripts/statement-diff.sh` で照合）。意味論・`harness/ast.rb`・凍結した主張は変えていない。

段階88（2026-12-05、`docs/decisions/2026-12-05-stateful-uniq.md`）で、段階78 の `arr_uniq_blk_call` を、状態を変えるブロックの一般の仕様
`arr_uniq_blk_inv` と要素が1つ以下の `arr_uniq_blk_short` の系にした。名前と主張は変えていない（`scripts/statement-diff.sh` で照合）。
意味論・`harness/ast.rb`・凍結した主張は変えていない。

段階89（2026-12-05、`docs/decisions/2026-12-05-float-hash-keys.md`）で、Hash のキーの比べ方を CRuby の `eql?` に合わせた（-0.0 と 0.0 を同じキーに、
NaN どうしを比べる場面は対象外に）。凍結した主張は変えていない。凍結していない補題で主張が変わったもの（ユーザーの承認待ち）:
- `hash_get`・`hash_key`（HashLemmas.lean）: 前 `hashKeyOk k = true → hashSendO a "[]" [k] st = (.ok ((es.lookup k).getD d), st)`、
  後 `hashKeyIn es k = true → hashSendO a "[]" [k] st = (.ok ((hashLookup es k).getD d), st)`（`key?` も同じ）。前の形は
  前提 `KeyAgrees es k` を足した `hash_get_agrees`・`hash_key_agrees` として残した
- `HashSame`（HashEqLemmas.lean）: 前 `∀ p ∈ es, fs.lookup p.1 = some p.2`、後 `∀ p ∈ es, hashLookup fs p.1 = some p.2`。これを結論に使う
  `eqH_hash_plain`・`binopM_hash_eq`・`binop_hash_eq`・`Specs.HashEq.same_map_call` に前提 `hasNaNKey es = false ∨ hasNaNKey fs = false` を足した
  （弱める方向。両方の Hash に NaN のキーがあると CRuby ではオブジェクトの同一性で結果が決まる）
- `hashInsert`・`hashErase` の定義を `keyNorm` で比べる形にした。`hash_set` などの文面は同じ
段階77 の `arr_uniq_call` は ArrayIndexLemmas.lean から ShiftUniqLemmas.lean に移し、`arr_uniq_eql_call` の系にした。段階88 の
`arr_uniq_blk_inv` は `arr_uniq_blk_eql_inv` の系にした。どちらも名前と主張は変えていない。

段階90（2026-12-05、`docs/decisions/2026-12-05-uniq-mutating-block.md`）で、ブロックが元の配列を書き換えうる一般の仕様 `each_arr_mut`・
`blockLoop_arr_mut`・`arr_uniq_blk_mut_inv` を足し、段階50 の `each_arr_stops`・`blockLoop_arr_stops` と段階89 の `arr_uniq_blk_eql_inv` を
その系にした（一般化）。名前と主張は変えていない（`scripts/statement-diff.sh` で照合）。意味論・`harness/ast.rb`・凍結した主張は変えていない。

段階91（2026-12-05、`docs/decisions/2026-12-05-uniq-range-hash-enum.md`）で、`uniq` のブロック1回ぶんの補題 `uniq_blk_step` を足し、
段階90 の `arr_uniq_blk_mut_inv` の証明をそれに寄せた（証明の書き直し。名前と主張は変えていない。`scripts/statement-diff.sh` で照合）。
新しい高階の仕様 `EachYieldsW` を足し、段階44 の `EachYields` がその系であること（`eachYields_of_eachYieldsW`）を示した。`EachYields` の
定義と、それを前提にした既存の定理は変えていない。意味論・`harness/ast.rb`・凍結した主張は変えていない。

段階92（2026-12-05、`docs/decisions/2026-12-05-uniq-receiver-mut.md`）で、意味論のブロックが例外で抜けたときの `frames` を直した
（`blockO`・`yieldBlkO`・`popFrameSt`。例外の前にブロックが書き換えた呼び出し元の変数を残す）。凍結した主張は変えていない。
凍結していない補題で主張が変わったもの:
- 等式の補題（意味論の定義の変更をそのまま写したもの）: `yieldBlkO_cons`（YieldLemmas.lean）の例外の場合の `frames` が
  `restoreVars E ls s.env :: F` から `restoreVars E ls s.env :: s.frames` に、`blockO_splat`（BlockSplatLemmas.lean）と
  `ewiBlk_pre`（EwiEnumLemmas.lean）の例外の場合から `frames := st.frames` を外した
- 前提を足したもの（弱める方向。ユーザーの承認待ち）:
  - `BlockRunOk`（BlockRunLemmas.lean）に6つめの条件「例外で終わるなら `frames` は `F` のまま」を足した。これを前提にする
    `Specs.IntTimes.int_times_call`・`int_times_eq_times`（と内部の `step`・`loop`）は前提が強くなった。`tame` な本体では
    `blockRunOk_of_tame` が新しい条件も示すので、`int_times_eq_times_tame` の主張は変わらない
  - `loop_while`・`loop_stops`・`loop_value`（EnumNextLemmas.lean）の StopIteration の場合に `s'.frames = F`（`st.frames`）を足した。
    使っている `Specs` の定理（LoopResult・EnumExtSum・EnumRangePeek・EnumPrimNext・EnumWithIndex・EachWithIndexEnum）の主張は変わらない
- 一般化（系として残したもの）: 段階57 の `each_assoc_stops`・`blockLoop_assoc_stops` を `each_assoc_mut`・`blockLoop_assoc_mut` の系に、
  段階91 の `hash_uniq_blk_inv` を `hash_uniq_blk_end` の系 `hash_uniq_blk_mut_inv` の系に、`enum_uniq_blk_inv` を `enum_uniq_blk_mut_inv` の系にした。
  名前と主張は変えていない

段階93（2026-12-05、`docs/decisions/2026-12-05-uniq-plain-bag.md`）で、Hash の `uniq` の本体を `hashUniqE` に変えたので、
本体を名指しする補題 `builtinEnumTarget_hashUniq` の右辺を `enumUniqE` から `hashUniqE` に書き換えた（定義の展開の等式で、弱めでも強めでもない）。
`hash_uniq_blk_end` ほかブロックつきの Hash#uniq の仕様は主張を変えず、証明に `block_given?` が真の枝を選ぶ段を足した。

段階96（2026-12-05、`docs/decisions/2026-12-05-group-by-hash.md`）は凍結した主張を変えていない。一般化（系として残したもの）:
段階95 の `arr_group_by_blk_inv` を、受け手の配列も書き換えうる `arr_group_by_blk_mut_inv` の系にした。`group_blk_step` を強めた
`group_blk_step_at`（`P` の前提を「`L` 以降の書き換え」から「`L` と値の配列の番地の書き換え」に弱め、値の配列の番地の増え方を結論に
足した）を足し、`group_blk_step` はその系にした。`tally_step`・`tallyItemE`・`TallyInv`・`tally_hin` を GroupTallyEnumLemmas.lean から
TallyGroupLemmas.lean に移し、段階94 の `arr_tally_eql_call` の証明をこれで書き直した。どれも名前と主張は変えていない

段階99（2026-12-05、`docs/decisions/2026-12-05-endless-range.md`）は凍結した主張を変えていない。意味論の `RangeEnd` に端のない側 `nil` を
足したので、`RangeEnd` についてすべての値で述べていた凍結していない補題のうち、`nil` の端で成り立たなくなるものに「端が `nil` でない」
前提を足した（どれも自動で埋まる既定の引数 `:= by simp` にしたので、端が Integer か Float の使い方は書き換えずに通る。前からある端の
値については主張は同じ。弱める方向の変更として 2026-12-05 にユーザーが決定カードで承認）:
- `RangeEnd.toValue_toFloat`（FloatRangeLemmas.lean）: `e ≠ .nil`
- `blockSendO_frange_step`（FloatRangeLemmas.lean）: `hi ≠ .nil`（終わりのない Integer 始まりの Range の Integer の幅の `step` は `infStepO` にした）
- `frange_step_inv`（FloatRangeLemmas.lean）: `lo ≠ .nil`・`hi ≠ .nil`
- `dispatch_frange_cover_range`（FloatRangeMoreLemmas.lean）: `lo ≠ .nil`・`hi ≠ .nil`（端のない Range の `cover?(Range)` は意味論の対象外にした）
- `frange_minmax_call`（FloatRangeMoreLemmas.lean）: `lo ≠ .nil`（始まりのない Range の `min` は RangeError）

意味論の定義の変更をそのまま写した等式の補題: `evalSend_frange`・`dispatch_frange`（FloatRangeLemmas.lean）は `frangeSend` に `mode` の引数を
足した形に（`sum`・`count`・`size` が Spinel モードで違うため）、`dispatch_frange` の前提は `frangeFallback hi f = false` に
（終わりのない Range の `to_a` を本体に渡さないため）、`frange_include_float`・`frange_include_int` は `frangeSend mode` に書き換えた。
`frangeIn`（FloatRangeMoreLemmas.lean）は終わりのない Range でいつも真になるように広げた（前からある端の値では同じ値）。
`Range#first` を Enumerable の本体（`rangeFirstM`）に渡すようにしたので、`EnumBuiltin "Range" "first" false` のインスタンス
（RubyMLemmas.lean）を消した（`(a..b).first` は本体を通ってもこれまでと同じ値を返す）。

段階103（2026-12-05、`docs/decisions/2026-12-05-endless-with-index.md`）は凍結した主張も既存の補題の主張も変えていない。意味論の
`enumrCallE` に `with_index` の Enumerator の `each`（`%with_index_each`）を足した（これまで意味論の対象外だった形だけが変わる）。
`blockLoop_endless_stops`（EndlessStepLemmas.lean）は、前提を弱めた一般の形 `blockLoop_endless_stops_le` の系にした（主張は同じ）。
`enumr_each_with_index_untilW`（EndlessIndexLemmas.lean）は共通の繰り返し `wi_core_untilW` から示すように証明を書き直した（主張は同じ）。

段階104（2026-12-06、`docs/decisions/2026-12-06-float-finite.md`）は凍結した主張も既存の補題の主張も変えていない。意味論も変えていない。
足したのは新しい定理だけで、段階103 の `float_step_inf_breaks`・`float_over_call`・`float_under_call` の前提 `hsz`・`hidx` を
一般に示した補題（`floatStepSize_infEnd`・`intToFloat_lt_inf`）から、前提を外した系（`float_step_inf_breaks_fin`・
`float_over_call_fin`・`float_under_call_fin`）を足した。

段階105（2026-12-06、`docs/decisions/2026-12-06-enumerator-block-value.md`）は凍結した主張を変えていない。意味論は、覚えたメソッドが
ブロックの値を使う Enumerator の `each`・`each_with_index`・`%with_index_each` を意味論の対象外にしていた枝を消した（これまで対象外だった
形だけが変わる）。既存の補題 `enumr_each_with_index_endW`・`enumr_each_with_index_yields`・`enumr_each_with_index_errW`・
`enumr_each_with_index_untilW`・`enumr_wi_each_untilW`・`each_with_index_enumr` から前提 `hcs`（覚えたメソッドがブロックの値を使わない）を
外した（**強める変更**。もとの主張は系として従う）。メソッドの本体の等式 `builtinEnumTarget_enumrEachWithIndex`・`builtinEnumTarget_wiEach`・
`builtinEnumTarget_enumrEachWithIndexNB` は、意味論の変更に合わせて右辺を変えた。

段階106（2026-12-06、`docs/decisions/2026-12-06-map-state-values.md`）は凍結した主張も既存の補題の主張も変えていない。意味論も変えていない。
ブロックの値が状態で決まる形の約束ごと `PackMapsW` と、その形の補題を足した。段階105 の `arr_map_packMaps`・`blockLoop_arr_vals` は新しい補題
（`arr_map_packMapsW`・`blockLoop_arr_valsL`）の系として証明し直し、`wi_core_maps`・`enumr_with_index_maps`・`enumr_each_with_index_maps`・
`enumr_wi_each_maps` は新しい補題と共有する段（`wiBody_ok`・`enumr_*_unfold`）で証明し直した（主張は同じ）。

段階107（2026-12-06、`docs/decisions/2026-12-06-map-mutating.md`）は凍結した主張も既存の補題の主張も変えていない。意味論も変えていない。
値の数を前もって決めない約束ごと `PackMapsD` と繰り返しの補題 `blockLoop_valsD` を足し、段階106 の `blockLoop_arr_valsL` と
`arr_map_packMapsW` は新しい補題（`blockLoop_valsD`・`arr_map_packMapsD`）の系として証明し直した（主張は同じ）。

段階108（2026-12-06、`docs/decisions/2026-12-06-enum-self-next.md`）は凍結した主張も既存の補題の主張も変えていない。意味論も変えていない。
Enumerator 自身を書き換えてよい形の `arr_enum_chunkStopsW` を足し、段階55 の `arr_packStopsW` はその系として証明し直した（主張は同じ）。

段階109（2026-12-06、`docs/decisions/2026-12-06-enum-stop-iter.md`）は凍結した主張も既存の補題の主張も変えていない。意味論も変えていない。
ブロックが例外で抜けてよい形の `arr_enum_chunkStopsE` と、ブロックが決まった番地を書き換えてよい `map` の一般形 `enumr_map_endWM` を足し、
段階108 の `arr_enum_chunkStopsW` と段階63 の `enumr_map_endW` はその系として証明し直した（主張は同じ）。

段階110（2026-12-06、`docs/decisions/2026-12-06-enum-self-select.md`）は凍結した主張も既存の補題の主張も変えていない。意味論も変えていない。
ブロックが決まった番地を書き換えてよい `select`・`reject`・`filter_map` の一般形 `enumr_select_endWM`・`enumr_reject_endWM`・
`enumr_filter_map_endWM` を足し、段階64・65 の `enumr_select_endW`・`enumr_reject_endW`・`enumr_filter_map_endW` はその系として
証明し直した（主張は同じ）。段階109 の `enumr_arr_map_mut` は切り出した `arr_enum_packYieldsW` を使う証明に組み直した（主張は同じ）。

段階111（2026-12-06、`docs/decisions/2026-12-06-enum-range-self.md`）は凍結した主張も既存の補題の主張も変えていない。意味論も変えていない。
受け手を問わない形 `enum_chunkStopsE`・`enumr_each_map_mut`・`enumr_each_select_mut`・`enumr_each_reject_mut`・`enumr_each_filter_map_mut`
を足し、段階109・110 の `arr_enum_chunkStopsE`・`enumr_arr_map_mut`・`enumr_arr_select_mut`・`enumr_arr_reject_mut`・
`enumr_arr_filter_map_mut`・`arrEnumRecv_of_append` と段階71 の `range_packStopsW` はその系として証明し直した（主張は同じ）。

段階112（2026-12-06、`docs/decisions/2026-12-06-aseq-self.md`）は凍結した主張も既存の補題の主張も変えていない。意味論も変えていない。
呼ぶときの状態の前提を任意にした形 `chunkStopsW_layer`・`enumr_pack_map_mut`・`enumr_pack_select_mut`・`enumr_pack_reject_mut`・
`enumr_pack_filter_map_mut` を足し、`packStopsW_layer` と段階111 の `enumr_each_map_mut`・`enumr_each_select_mut`・`enumr_each_reject_mut`・
`enumr_each_filter_map_mut` はその系として証明し直した（主張は同じ）。

段階113（2026-12-06、`docs/decisions/2026-12-06-map-exc.md`）は凍結した主張も既存の補題の主張も変えていない。意味論も変えていない。
ブロックが例外で抜けてよい形 `ChunkStopsE`・`chunkStopsE_layer`・`arr_aseq_y_stopsE`・`aseq_enum_chunkStopsE`・`enumr_map_stopsE` を足し、
`arr_aseq_y_stopsW` と段階112 の `aseq_enum_chunkStopsW` はその系として証明し直した（主張は同じ）。

段階114（2026-12-06、`docs/decisions/2026-12-06-select-exc.md`）は凍結した主張を変えていない。ブロックが例外で抜けてよい形
`enumr_select_stopsE`・`enumr_reject_stopsE`・`enumr_filter_map_stopsE` を足した。意味論の誤り（端のない Range の `reverse_each`）を直したので、
`frangeBlockFallback` に終わりの端の引数を足し（`frangeBlockFallback lo hi f`）、`stepMoreO` に2つの枝を足した。非凍結の補題
`sendBlock_frange`（FloatRangeLemmas.lean）の前提 `hb` は `frangeBlockFallback lo f = false` から `frangeBlockFallback lo hi f = false` に
なった。新しい値は古い値が false なら false なので、前提は弱まり、補題は強まった（呼び出し側は変えていない）。`DenoteProof.lean` の
`blockDispatchO_congr`・`blockDispatchO_eventually` は証明の中の名前を合わせただけ。

段階115（2026-12-06、`docs/decisions/2026-12-06-reverse-each.md`）は凍結した主張も既存の補題の主張も変えていない。意味論の定義
（`enumrKinds`・`enumrWrapNames`・`enumrNextOkE`・`aryWhileMethods`・`builtinEnumBlockNames`・`builtinEnumPlainNames`）の値は変わったが、
既存の補題はどれも証明を直さずに通った。`ReverseEachLemmas.lean` と `Specs/ReverseEachSpec.lean` を足した。
