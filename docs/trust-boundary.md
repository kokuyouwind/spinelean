# 信頼の境界

何が「証明済み」で、何が「テスト済み」で、何が「信頼する基盤」（TCB。定理の前提条件とは別のもの）かの一覧。信頼する基盤が増減したら更新する。

このファイルには主要な定理・テストの方法・信頼する基盤をまとめ、長い一覧は `docs/trust-boundary/` に分けた（2026-12-04）。

| ファイル | 中身 |
| --- | --- |
| [trust-boundary/lemmas.md](trust-boundary/lemmas.md) | 段階ごとの補題と、Ruby ファイルごとの仕様の定理（`Specs/`）の一覧 |
| [trust-boundary/statement-history.md](trust-boundary/statement-history.md) | 段階ごとに意味論の定義を広げたとき、凍結した主張と既存の補題の文面がどう変わったか（変えていないか）の記録 |
| [trust-boundary/semantics.md](trust-boundary/semantics.md) | 意味論の段階ごとの範囲・意味論の対象外・テストプログラム |

## 証明済み

`lean/SpinelSem/` の全ファイルのすべての定数が対象。許可する axiom は `propext` / `Classical.choice` / `Quot.sound` だけ。
`scripts/AxiomAudit.lean`（`make check` の `proofs`）が、`lean/SpinelSem/` の全ファイルの
すべての定数について、依存する公理がこの3つだけであること、`axiom`・`@[implemented_by]`・`@[extern]`・`unsafe` がないこと、
`opaque`（`partial def` を含む）が証明の外の表示用のものだけであることを確かめる（docs/decisions/2026-12-04-axiom-audit.md）。
手で並べた定理の一覧（`lean/Checks.lean` の `#print axioms`）は 2026-12-04 にやめた。一覧が受け持っていた「主要定理がなくなると気づく」役目は、
同じ検査が「凍結した主張（`Correct.lean` の引数のない `Prop`）のそれぞれに、それを型に持つ定理がある」ことを見て受け継ぐ
（docs/decisions/2026-12-04-remove-checks-lean.md）。

### 基本の性質

| 定理 | 内容 |
| --- | --- |
| `IntMode.check_spinel_eq_cruby` | int64 に収まる値なら、Spinel モードの演算結果の検査は CRuby モードと同じ |
| `evalLit_spinel_eq_cruby` | int64 に収まるリテラルなら、両モードで同じ値 |
| `IntMode.check_cruby` | CRuby モードの検査は失敗しない |
| `Value.truthy_eq_false_iff` | 偽になる値は false と nil だけ |

### DSL の例

| 定理 | 内容 |
| --- | --- |
| `Examples.fact_wf` / `fibAcc_wf` / `altSquares_wf` | DSL の例が整形式（`decide +kernel`） |
| `Examples.fact_denote` | DSL で書いた階乗のモデルが素朴な階乗と一致する |

### RecFn のコード生成（主要定理、凍結）

| 定理 | 内容 |
| --- | --- |
| **`codegen_correct_cruby : CodegenCorrectCRuby`** | 主要定理。整形式の `RecFn` から生成したプログラムを CRuby モードで評価すると、十分な fuel でモデルの値を1行出力して正常終了する |
| **`codegen_correct_spinel : CodegenCorrectSpinel`** | 主要定理。入力と途中の値がすべて int64 に収まる（`InRange`）なら、Spinel モードでも同じ |
| `RecFn.eval_body` / `RecFn.runProgram_correct` / `IExpr.eval_toExpr` ほか | 上の証明の部品（`CodegenLemmas.lean`、`CodegenProof.lean`） |
| **`codegen_correct : CodegenCorrect`** | 統一版の主要定理（`RecFn`、モードを引数にした形）。モード `m` の範囲の制限に収まる（`RecFn.InRangeIn`。CRuby は常に真、Spinel は Ruby と同じ順で評価して途中の値が int64 に収まる `InRangeLazy`）なら、`m` で評価するとモデルの値を出力して正常終了する。上の2本はこの系（`InRange → InRangeLazy`） |
| **`codegen_exact : CodegenExact`** | 統一版の境界の定理（`RecFn`）。入力と本体のリテラルが int64 に収まるとき、制限に収まるならモデルの値、収まらないなら出力なしの `RangeError` |
| `RecFn.denoteL_cruby` / `inRangeLazy_of_inRange` / `eval_bodyL` / `raise_body` / `IExpr.evalL_toExpr` / `IExpr.raiseL_toExpr` ほか | 上の証明の部品（`RecLazy.lean`） |
| `Examples.lazyRec_strict` / `lazyRec_codegen_spinel` | 正格版の `InRange` が必要条件でない例（使われない再帰の引数だけが溢れる）。`InRange` は偽、`InRangeLazy` は真で、生成した `lazy_rec(1, 2**40)` は Spinel モードで 1 を出力する |

### GenFn のコード生成（主要定理、凍結）

| 定理 | 内容 |
| --- | --- |
| **`gen_codegen_correct_cruby : GenCodegenCorrectCRuby`** | 主要定理（一般の再帰 `GenFn`）。モデルが値 v を持つ（`Denotes`）なら、生成したプログラムを CRuby モードで評価すると v を1行出力して正常終了する |
| **`gen_codegen_correct_spinel : GenCodegenCorrectSpinel`** | 主要定理。入力と途中の値がすべて int64 に収まる（`GenFn.InRange`）なら、Spinel モードでも同じ |
| `GenFn.eval_body` / `GenFn.runProgram_correct` / `GExpr.eval_toExpr` / `GenFn.denoteM_mono` ほか | 上の証明の部品（`GenProof.lean`） |
| `Examples.fib_denotes` | GenFn で書いた2回の再帰の fib のモデルが、どんな n でも素朴な `fibSpec n` という値を持つ |
| `Examples.fib_codegen_cruby` / `fib_codegen_spinel` | 生成した fib は CRuby モードでどんな n でも、Spinel モードで n ≤ 92 なら `fibSpec n` を出力する |
| `Examples.gcd_denotes` / `gcd_codegen_cruby` / `gcd_codegen_spinel` | GenFn で書いたユークリッドの互除法（`/ %` を使う一般の再帰）。非負の a, b でモデルは `Nat.gcd a b` で、生成した gcd は CRuby モードで、int64 に収まれば Spinel モードでもそれを出力する |
| **`gen_codegen_correct : GenCodegenCorrect`** | 統一版の主要定理（`GenFn`、モードを引数にした形）。`Denotes` かつモード `m` の範囲の制限に収まる（`InRangeIn`。CRuby は常に真、Spinel は `InRange`）なら、`m` で評価すると v を出力して正常終了する。上の `gen_codegen_correct_cruby` / `_spinel` はこの系 |
| **`gen_codegen_exact : GenCodegenExact`** | 統一版の境界の定理。入力と本体のリテラルが int64 に収まるとき、制限に収まるなら v を出力、収まらないなら出力なしの `RangeError`。CRuby は常に前者、Spinel は `InRange` で分かれる（モデルの上での話） |
| **`gen_codegen_range_error_spinel : GenCodegenRangeErrorSpinel`** | 範囲外の定理。CRuby モードのモデルが値を持つのに途中の値が int64 に収まらない（`InRange` でない）なら、入力と本体のリテラルが int64 に収まる限り、Spinel モードでは何も出力せずに `RangeError` で止まる |
| `GExpr.raise_toExpr` / `GenFn.raise_body` / `GenFn.runProgram_raises` / `GenFn.denoteChecked_inInt64` ほか | 上の証明の部品（`GenRangeError.lean`） |
| `Examples.fib_not_inRange` / `fib_codegen_spinel_overflow` | 93 ≤ n なら fib は InRange でなく、生成した fib は Spinel モードで出力なしの RangeError で止まる（`fibSpec 93` はカーネルで計算） |
| `Examples.fib_wf` / `ack_wf` / `pow2_wf` / `gcd_wf` / `digits_wf` | GenFn の例が整形式（`decide +kernel`） |

### 持ち上げ（主要定理、凍結）

| 定理 | 内容 |
| --- | --- |
| **`lift_method_correct : LiftMethodCorrect`** | 持ち上げの定理（段階0）。Ruby のメソッド定義 `d` が `GenFn` に持ち上がる（`liftMethod d = some f`）なら、`def d ...; puts d(xs)` をモード `m` で評価すると、`Denotes` と `InRangeIn` のもとでモデルの値を出力して正常終了する |
| **`lift_program_correct : LiftProgramCorrect`** | 持ち上げの定理（プログラム全体）。`liftProgram p = some (f, calls)` なら、`p` は呼び出しごとのモデルの値を順に出力して正常終了する |
| `liftExpr_sound` / `liftMethod_sound` / `liftProgram_sound` | 持ち上げた結果を生成し直すと、元の AST とちょうど一致する（`f.codegen = d`）。持ち上げた関数は整形式 |
| `GenFn.call_evals` / `GenFn.runTop_calls` / `GenFn.programMany_correct` | `def f ...` に続く `puts f(...)` の列はモデルの値を順に出力する（`LiftProof.lean`） |
| `FromRuby.fib_lift` / `gcd_lift`（と `_program`） | `tests/programs/fib.rb` / `gcd.rb` から生成した AST は、`Examples.fib` / `Examples.gcd` にちょうど持ち上がる（`rfl`、カーネルで計算） |
| **`FromRuby.fib_rb_cruby` / `fib_rb_spinel` / `fib_rb_spinel_overflow`** | fib.rb の `fib` は、CRuby モードでどんな n でも、Spinel モードで n ≤ 92 なら `fibSpec n` を出力し、93 ≤ n なら出力なしの RangeError |
| **`FromRuby.gcd_rb_cruby` / `gcd_rb_spinel`** | gcd.rb の `gcd` は、非負の a, b（Spinel モードでは int64 に収まるもの）で `Nat.gcd a b` を出力する |
| **`FromRuby.fib_rb_program` / `gcd_rb_program`** | fib.rb / gcd.rb をそのまま実行すると、どちらのモードでも `6765` / `6`・`21` を出力して正常終了する |

### 翻訳の定理（主要定理、凍結）と仕様の証明の土台

| 定理 | 内容 |
| --- | --- |
| **`denote_correct_thm : DenoteCorrect`** | 新しい土台の一般の定理（段階1、`DenoteProof.lean`）。fuel 切れでない結果 `r` について、「十分大きな fuel の評価器 `eval` の結果が `r`」⇔「十分大きな呼び出しの深さ・while の上限で、翻訳 `denote (table ms k) e` の結果が `r`」 |
| **`runDenote_correct_thm : RunDenoteCorrect`** | 同じことをプログラム全体（`runProgram` と `runDenote`）で言った形。Spinel の Bignum 昇格の後処理（`spinelPromotion`）も両側で同じ |
| `eval_mono` / `denote_of_eval` / `eval_of_denote` / `runDenote_correct` ほか | 上の証明の部品（`DenoteProof.lean`）。`RubyM` のモナドの法則（`RubyM.lean`） |
| `runProgram_of_noWhile` / `GenFn.program_noWhile` ほか | `while` を含まないプログラムでは `runProgram` の後処理は何もしない。DSL から生成したプログラムは `while` を含まない（`NoWhile.lean`）ので、凍結済みの主張の意味は変わらない |
| `FromRuby.*.Code.«m_eq»` | 生成した読める Lean のコード（do 記法）は、翻訳 `denote call «m».body` とちょうど同じ（生成物の中で `simp` で証明） |
| `whileM_inv_eq` / `table_call_pure` / `callsProgram_correct` ほか | 仕様を証明するための補題（`RubyMLemmas.lean`）。while の不変条件、メソッド呼び出し、`def` と `puts` の列のプログラム |
| **`Specs.Fib.fib_rb_cruby` / `fib_rb_spinel` / `fib_rb_spinel_overflow` / `fib_rb_program` / `Specs.Gcd.gcd_rb_cruby` / `gcd_rb_spinel` / `gcd_rb_program`** | 段階0の同名の7本を、持ち上げ（`GenFn`）を使わずに新しい土台から証明したもの。主張（型）が段階0とちょうど同じことを `rfl` で確かめている |
| **`Specs.Prime.prime_rb` / `prime_rb_program`** | prime.rb の `prime?(n)` は、CRuby モードでどんな n でも、Spinel モードで n ≤ 2^62 なら「n が素数か」（`IsPrime`、Mathlib なしで定義）を出力する。while の不変条件で証明 |
| **`Specs.Collatz.collatz_rb` / `collatz_rb_program`** | collatz.rb の `collatz(n)` は、`CollatzSteps B n K`（n から 1 まで K 手、途中の値は B 以下）なら K を出力する（Spinel モードでは `3B + 1` と K が int64 に収まること）。停止は前提に置く |
| **`Specs.EvenOdd.even_rb` / `evenOdd_rb_program`** | even_odd.rb の相互再帰 `even?` / `odd?`。int64 に収まる非負の n で `even?(n)` は「n が偶数か」を出力する |

段階ごとの補題と、Ruby ファイルごとの仕様の定理は [trust-boundary/lemmas.md](trust-boundary/lemmas.md)。
主張の由来と、段階ごとの変更の記録は [trust-boundary/statement-history.md](trust-boundary/statement-history.md)。

**定理が言っていないこと**: 意味論（`Eval.lean`）が CRuby / Spinel の本当の挙動と一致すること
（差分テストで確かめる）、AST → Ruby ソースの文字列化が正しいこと（Prism の再パースで確かめる）、
範囲外の入力で Spinel が RangeError になること（`GenCodegenExact` / `CodegenExact` で示した）。

## テスト済み

| 対象 | 方法 |
| --- | --- |
| Lean の意味論（CRuby モード）と CRuby の一致 | `harness/compare.rb` が `tests/programs/*.rb` を Prism で JSON にし、`spinel-sem cruby` と CRuby で実行して比較 |
| Lean の意味論（Spinel モード）と Spinel の一致 | 同じく `spinel-sem spinel` と Spinel バイナリで比較 |
| CRuby と Spinel の挙動の一致 | 同じテストプログラム集を両方で実行して比較 |
| AST → Ruby ソースの文字列化（`lean/SpinelSem/Print.lean`） | `harness/gen_check.rb` が生成ソースを Prism で再パースし、Lean が生成した AST と一致するか検査 |
| DSL から生成したコードの振る舞い | `harness/gen_check.rb` がモデルの値・Lean(cruby/spinel)・CRuby・Spinel を比較。int64 に収まる例ではすべてが一致。境界の定理（`CodegenExact` / `GenCodegenExact`）の前提を満たす範囲外の例では、Spinel と Lean(spinel) がともに出力なしの RangeError になることも確かめる。RecFn の fact・fib_acc・alt_squares・lazy_rec（範囲は `InRangeLazy` で判定）に加えて GenFn の fib・ack・pow2・gcd・digits |
| Float（リテラルの丸め・四則演算・比較・変換・`to_s`） | `harness/float_check.rb` がランダムな倍精度の値と演算を並べたプログラムを CRuby・Spinel・Lean(cruby)・Lean(spinel) で実行して比較（`make check` では 1,200 行の `float-check`。2026-11-30 に 30,000 行で全一致）。段階9から `%` と `round(n)` も作り、負の桁数の `round` は CRuby と Lean(cruby) だけで比べる（2026-11-30 に 10 万行あまりで全一致）。段階13から `floor(n)` / `ceil(n)` も作る（負の桁数は CRuby と Lean(cruby) だけ。2026-12-01 に 3 万行あまりで全一致）。段階15から 15 桁以上の `round(n)` も CRuby と Lean(cruby) だけで比べる（2026-12-01 にランダムな 12,161 件と float-check の 4,500 行で全一致） |
| 実証「to_s と to_i の往復」の Ruby の版と組み込みの一致 | `harness/int_base_check.rb` がランダムな整数・基数・文字列で `int_to_s`・`str_to_i`・`roundtrip` を呼ぶプログラムを CRuby・Spinel・Lean(cruby)・Lean(spinel) で実行して比較し、同じ値で Ruby の版と組み込みの `Integer#to_s(base)`・`String#to_i(base)` が同じかを CRuby と Spinel で確かめる（意味論は `to_s(base)`・`to_i(base)` を持たない。接頭辞 0x・0b・0o・0d の文字列は除く）。`make check` では固定シードの 300 組（`int-base-check`）。2026-12-02 にシード 2・3 の 2,000 組ずつで全一致 |
| 実証「Integer#times の裏づけ」の Ruby の版と組み込みの一致 | `harness/int_times_check.rb` がランダムな受け手とブロックの本体（出力・`next`・`break`・ブロックの中の `return`・受け手の変数の書き換え）で `int_times` を CRuby・Spinel・Lean(cruby)・Lean(spinel) で実行して比べ、同じブロックの組み込みの `times` が CRuby と意味論で同じ出力になることを確かめる。例外で止まるブロックは 1 つずつ別のプログラム。Spinel の組み込みの `times` とは受け手を書き換えないブロックだけで比べる（書き換えると Spinel は回数が変わり、`x += 1` では止まらない。既知のバグ）。`make check` では固定シードの 60 個と例外 3 個（`int-times-check`） |
| 実証「暦の往復」の Ruby の版と CRuby の date ライブラリの一致 | `harness/date_jd_check.rb` がランダムな通日と年月日（有効でないものも含む）で `jd_to_gregorian`・`jd_roundtrip`・`gregorian_to_jd`・`valid_civil?`・`civil_roundtrip` を呼ぶプログラムを CRuby・Spinel・Lean(cruby)・Lean(spinel) で実行して比較し、同じ値で Ruby の版と CRuby の date ライブラリ（C で書かれた `Date.jd`・`Date.civil(...).jd`・`Date.valid_civil?`、いずれも `Date::GREGORIAN`）が同じかを CRuby で確かめる（負の月・日は Date が末尾から数えるので `valid_civil?` の比較から除く）。`make check` では固定シードの 200 組（`date-jd-check`）。2026-12-02 にシード 7 の 1,000 組（Date との比較 4,543 個）で全一致 |
| ブロックなしの `step` が返す ArithmeticSequence（段階81。docs/decisions/2026-12-04-arith-seq.md） | `harness/arith_seq_check.rb` がランダムな始まり・終わり・幅（Integer と Float、逆向き、空の列、端を含まない Range、`(a..b) % s`）で ArithmeticSequence を作り、`to_a`・`size`・`first(n)`・`map`・`include?`・Integer だけの列の `sum`・`last`・`last(n)` を CRuby・Spinel・Lean(cruby)・Lean(spinel) で比べ、Spinel が配列にするので違う `begin`・`end`・`step`・`exclude_end?`・引数なしの `first`・`==`・`next`・`each` と `each_with_index` の値・端を含まない空の列の `last` は CRuby と Lean(cruby) で比べる（reports/2026-12-04-arith-seq-array.md）。`make check` では固定シードの 150 組（`arith-seq-check`）。2026-12-04 にシード 1・2・4・7・8 の 300 組ずつで全一致。段階82 から、Integer だけの列の `size`・`last`・`last(n)` が `each` の値の列と一致することは証明済み（`enumr_aseq_size`・`enumr_aseq_last`・`enumr_aseq_last_n`。docs/decisions/2026-12-04-aseq-size-last.md）。差分テストが確かめるのは、その式と CRuby の式が同じことと、Float が絡む列。段階83 から、Integer だけの列の `sum` と引数1つのブロックの `map` も証明済み（`enumr_aseq_sum`・`enumr_aseq_map_blk1`。docs/decisions/2026-12-04-aseq-sum.md）。段階84 から、キーワード引数の `step`（`to:` を含む形）と終わりのない列（`b.step`・`b.step(nil, s)` の `first(n)`・`first`・`size`・`take`・`find`・`break` で止める `each`・ブロックつきの呼び出し）も3者で比べ、Spinel が違う `by:` だけの形・Float が絡む終わりのない列のブロックつきの呼び出し・Float の無限大の終わり・`next`・`last` の RangeError などは CRuby と Lean(cruby) で比べる（reports/2026-12-04-step-by-only.md ほか束 T26。docs/decisions/2026-12-04-endless-step.md）。段階85 から、Integer の終わりのない列の `next`・`peek` も3者で比べ、終わりのない列の `first(n)`（`n ≥ 1`）・`next`・`peek` は証明済み（`enumr_aseq_inf_first`・`enumr_aseq_inf_next`・`enumr_aseq_inf_peek`。docs/decisions/2026-12-05-endless-aseq.md）。段階86 から、終わりのない列の `take(n)`・`find`・`take_while` も証明済み（`enumr_aseq_inf_take`・`enumr_aseq_inf_find`・`enumr_aseq_inf_take_while`。docs/decisions/2026-12-05-endless-take-chunk-raise.md）。差分テストが確かめるのは、Float が絡む列と `each_with_index` など証明していない使い方 |
| サブセット内のランダムなプログラムでの振る舞い | `harness/fuzz.rb`（docs/decisions/2026-11-29-fuzzer.md）が型の付くランダムなプログラムを CRuby・Spinel・Lean(cruby)・Lean(spinel) で実行して分類し、不一致を縮小する。`make check` では固定シードの 60 本（`fuzz-smoke`）。プログラム生成器の AST と Prism での再パース結果の一致も毎回確かめる。段階13から Proc（とらえた変数を共有する proc / lambda、`call`、`&b` を受け取るメソッドとブロック・`&q` での呼び出し、lambda の `return`）も作り、とらえる変数の解析（`cvar` / `cassign`）を生成器の側でも行って Prism の結果と照合する（2026-12-01 に Proc を含むプログラム 1100 本で新しい種類の不一致なし）。段階14から、yield で呼ばれるブロックの `return (e) if c`、`&b` のブロックの `break (e) if c`、`((e) % 10**15).floor(-k)` などの Integer の丸めも足す（2026-12-01 にシード 41 の 300 本とシード 42 の Proc ありの 300 本で新しい種類の不一致なし）。段階15から、3割くらいのプログラムに `begin w -= 1; ...; end while (w > 0)`（か `until`）も足す（2026-12-01 にシード 41 の 300 本で新しい種類の不一致なし）。段階16から、3割くらいのプログラムに、proc の `return (e) if c` を使うメソッドと、その proc を受け取って呼ぶメソッドも足す（2026-12-01 にシード 41 の 300 本で新しい種類の不一致なし。シード 42 の Proc ありの 300 本で Spinel のコンパイルエラーが1件。段階17で手で縮め、2つの Spinel のバグ `yield-block-return-nilable`・`proc-arg-yield-poly` に分類した）。段階17から、3割くらいのプログラムに Integer のキーの Hash のリテラル・`fetch`・`size`・`[]=`・`delete`・`each do |k, v|` も足す（2026-12-01 にシード 41 の 60 本・シード 43 の 120 本・シード 42 の Proc ありの 60 本で、新しい Spinel のバグ `hash-fetch-nilable-default` を1件見つけて分類。ほかに新しい種類の不一致なし）。段階18から、3割くらいのプログラムに Integer の配列と Hash の `sum`・`sum { }`・`select { }.sum`・`reject { }.sum`・`h.map { }.sum`・`h.select { }.size`・`h.sum { }` も足す（2026-12-01 にシード 7・11 の 400 本で、新しい Spinel のバグを2件（`hash-fetch-default-lazy` は分類、空の `{}` のコンパイル拒否は生成を避けた）見つけた。ほかに新しい種類の不一致なし）。段階19から、`a.count`・`a.count { }`・`h.count { |k, v| }`・`a.min`・`a.max`・`a.sort[0]`・`a.inject { |x, y| }`・`a.inject(1) { |x, y| }` も足す（2026-12-01 にシード 7・11 の 400 本で段階19 のメソッドによる不一致なし）。段階20から、`a.each_with_index { |x, y| e }.size` と、Hash をそのまま出す `puts(h)` も足す（2026-12-01 にシード 7 の 150 本・シード 11 の 250 本で段階20 による不一致なし）。段階21から、配列をそのまま出す `puts(a)` と、配列と Hash を入れ子にした配列の `to_s` も足す（2026-12-01 にシード 21・22 の 400 本で段階21 による不一致なし。シード 22 の 45 本目に段階21 と関係のない未分類の差 `nil % x` の例外クラスが1件。段階22 で手で縮め、Spinel のバグ `binop-nil-arg-checked-first` に分類した。段階22 で同じシードの 120 本を流し直して新しい種類の不一致なし）。段階29から、整数の式の途中に `p(e)` も 4% くらい挟む（2026-12-01 にシード 1〜5 の 300 本で新しい種類の不一致なし） |
| `harness/ast.rb` が手で写している表と、レシーバなしの呼び出しの読み方が頼る表（2026-12-04。docs/decisions/2026-12-04-receiverless-calls.md） | `harness/tables_check.rb`（`make check` の `tables-check`）が、(1) 生成物 `harness/core_methods.rb`（Object・Kernel・main が持つメソッドの名前と、self になりうる組み込みのクラス・モジュールが Object より手前で持つメソッドの名前、2026-12-05 から `C.new` を読まない組み込みのクラス・モジュールの名前 `CLASSES`）が、固定した CRuby を何も読み込まずに起動して調べた結果と一致すること、(2) `harness/ast.rb` の `EXC_CLASSES`・`IS_A_CLASSES`・`OPEN_CLASSES`・`GEN_NAMES` が意味論の定義（`spinel-sem tables` が出す。例外クラスは `isExcClass`、ほかは `builtinClassNames`・`openableClasses` と `builtinMethodNames`・`primEnumrNames`・`structGenNames`）と一致し、`TOP_RESERVED` が意味論の `reservedMethodNames` を含むこと、(3) `harness/implicit_calls_probe.rb` が固定した CRuby で実測した「Ruby が値に暗黙に問い合わせる名前」（意味論が組み込みの値に持つメソッドと演算子を、52 種類の値・引数 0〜3 個・ブロック 12 通りで総当たりし、構文の形も流す。いまは 18 個）が、どれもトップレベルに定義できない名前であることを確かめる。実測は総当たりの範囲の中でしか言えない |

比較するのは stdout・終了ステータス・例外クラス。

意味論の段階ごとの範囲と、意味論の対象外にしたものは [trust-boundary/semantics.md](trust-boundary/semantics.md)。

## 既知の差分・意味論の対象外（注釈つきで分類）

| 注釈 | 内容 | テストプログラム |
| --- | --- | --- |
| `# known-diff: spinel-int64-overflow` | CRuby と Spinel の差分。Spinel は int64 を超えると `RangeError` で exit 1。Lean の Spinel モードはこれを再現する | `fib_acc_92.rb`, `fact_25.rb`, `overflow_after_output.rb`, `div_overflow.rb`, `object_overflow.rb`, `op_assign_overflow.rb` |
| `# known-diff: spinel-to_i-overflow` | `String#to_i` の結果が int64 を超えると、Spinel は `RangeError`（CRuby は多倍長）。Lean の Spinel モードはこれを再現する | `string_to_i_overflow.rb` |
| `# known-diff: spinel-to_i-0d-prefix` | `"0d12".to_i` は CRuby で 12、Spinel で 0。Lean の Spinel モードは対象外（`lean-out-of-model: spinel` も併記） | `string_to_i_0d.rb` |
| `# known-diff: spinel-float-to-i-bignum` | int64 に収まらない Float を `to_i`・`round` などで Integer にすると、CRuby は多倍長、Spinel は `RangeError`。Lean はモードごとに再現する | `float_to_i_big.rb` |
| `# known-diff: spinel-float-mod-sign-underflow` | `Float#%` で積 `y * mod` が 0 にアンダーフローすると、CRuby は符号を合わせず（右辺が正でも負の結果）、Spinel は合わせる。Lean はモードごとに再現する | `float_mod_underflow.rb` |
| `# known-diff: spinel-float-round-negative-digits-double` | 負の桁数の `Float#round` を Spinel は倍精度で計算するので、2^53 を超える値などで CRuby と違う。Lean の Spinel モードは対象外（`lean-out-of-model: spinel` も併記） | `float_round_neg_digits.rb`, `float_floor_ceil_neg_digits.rb`（負の桁数の `floor` / `ceil` も同じ） |
| `# known-diff: spinel-float-round-15-digits-decimal` | 15 桁以上の `Float#round(n)` を Spinel は10進の文字列に直して丸めるので、CRuby（有理数）と違う値になることがある。Lean の Spinel モードは対象外（`lean-out-of-model: spinel` も併記） | `float_round_digits15.rb` |
| `# known-diff: spinel-array-sum-float-init` | Float の初期値を渡した `Array#sum`（`[0.1, 0.2, 0.3].sum(0.0)`）を、CRuby の `rb_ary_sum` は補正せずに `+` で足し、Spinel は Kahan-Babuska の補正つきで足す（Enumerable の `sum(0.0)` は CRuby も補正する）。Lean の Spinel モードは対象外（`lean-out-of-model: spinel` も併記。`reports/2026-12-01-array-sum-float-init.md`） | `float_sum_init.rb` |
| `# known-diff: spinel-static-class` | 定義より前の `C.new` は CRuby で NameError、Spinel ではコンパイル時に解決されて動く。Lean の Spinel モードは対象外（`lean-out-of-model: spinel` も併記） | `object_undefined_class.rb` |
| `# lean-out-of-model: spinel` | Lean の Spinel モードでは挙動を定めない | `big_literal.rb`, `case_big_pattern.rb`, `while_promote.rb`（Spinel は昇格して CRuby と同じ値）, `while_overflow.rb`（昇格しない形。Spinel は `RangeError` なので `known-diff` も併記） |
| `# spinel-refuses: <理由>` | CRuby では動くが Spinel がコンパイルしない（Spinel の制約で spinelean の Ruby の外）。Spinel が `SpinelCompileError` になることを期待し、CRuby と Lean(cruby) の一致を確かめる（コンパイルできるようになったら STALE） | `yield_recursive.rb`（ブロックを使って再帰するメソッド）, `case_range_big_pattern.rb`（int64 の外を端にした Range。Spinel は Range の両端を int64 で持つ） |
| `# spinel-bug: <reports/ の下書き>` | 見つけた Spinel のバグの回帰用。Spinel が Lean(spinel) とも CRuby とも違うことを期待する（直ったら STALE） | `spinel_bug_call_arg_order.rb`, `spinel_bug_const_divisor.rb`, `spinel_bug_empty_interp.rb`（空の式展開でコンパイラが異常終了）, `spinel_bug_times_receiver.rb`（`n.times` のブロックで n を書き換えると回数が変わる）, `spinel_bug_blockless_yield.rb`（ブロックなしでしか呼ばないメソッドの `yield` の値の型が決まらず、C がコンパイルできない）, `spinel_bug_yield_args_skipped.rb`（ブロックなしで呼ばれたメソッドの `yield(e)` が e を評価しない）, `float_round_neg_zero.rb`（桁数がリテラルの `round(n)` が `-0.0` を `0.0` にする）, `float_round_poly.rb`（poly の `round(n)` が CRuby の補正をしない）, `yield_block_return_nilable.rb`（nil になりうる値を yield するメソッドに `return` するブロックを渡すと C がコンパイルできない）, `proc_arg_yield_poly.rb`（proc を引数に渡すメソッドの `yield` の型）, `hash_fetch_nilable_default.rb`（値が nil になりうる Hash の、nil になりうる既定値の `fetch` で C がコンパイルできない）, `enum_capture_spinel.rb`（配列の `reject` と Hash の `select`・`reject` がブロックの後の値を使う）, `hash_map_add_key.rb`（Hash の `map` で新しいキーを足しても RuntimeError にならない）, `range_sum_huge.rb`（要素が 2^30 個を超える `Range#sum`）, `hash_fetch_default_lazy.rb`（キーがあると `fetch` の既定値の例外が出ない）, `empty_hash_literal_key.rb`（空の `{}` のキーが String になりコンパイルを断る）, `empty_range_inject.rb`（空の Range の初期値なしの `inject` が始点を返す）, `spinel_bug_find_index_array_miss.rb`（配列を値に渡した `find_index` が見つからないと TypeError）, `spinel_bug_arith_seq_array.rb`（ブロックなしの `step` が ArithmeticSequence でなく配列になる） |

期待した差分が消えたら `STALE` として失敗するので、注釈の消し忘れも検出できる。

## 信頼する基盤（TCB）

- **Lean 4.36.0 のカーネルと標準ライブラリ**（`lean/lean-toolchain` で固定）。段階6から、コアの IEEE 754 の論理モデル `Float.Model`
  （`Init/Data/Float/Model`）も意味論の定義の一部として使う。`Float.Model` が IEEE 754 の round-to-nearest-even を正しく定義していることは
  Lean の側でも証明されておらず、CRuby / Spinel との差分テスト（`float-check`）で確かめている
- **CRuby 4.0.4 / Spinel 2026.10.25（2814693f6）** を差分テストの基準にしている。意味論の正しさの根拠はこの二つとの一致
- **Ruby ソース → 意味論の AST の変換**（2026-11-30 から本命の定理の信頼する基盤。`docs/decisions/2026-11-30-ruby-lift.md`）:
  Prism 1.8.1（CRuby 4.0.4 同梱）、`harness/ast.rb`（Prism → JSON。段階2から文字列リテラルのエスケープの展開（Prism の `unescaped`）と
  JSON の文字列の読み書きも含む。段階3からクラスの定義、レシーバのない呼び出しのうちクラスのメンバーと同じ名前のものを `self.f(...)` に読むこと、組み込みの定数と同じ名前のクラスを読まないことも含む。段階4から配列リテラル、`attr_writer` / `attr_accessor`、ブロックの引数と Prism が決めるブロックの中だけの変数も含む。段階5から `yield` と、クラスのメソッドへのブロックつきの呼び出しも含む。段階6から Float のリテラルのソースを仮数と指数に分けること
  （CRuby がそれを読んだ値と Prism の値の一致を毎回確かめる）と、`to_f`・`floor`・`ceil`・`round` の呼び出しも含む。段階7から `block_given?`、`next` / `break`（ブロックと while の中かどうかの判定を含む）、
  トップレベルのメソッドへのブロックつきの呼び出しも含む。段階8から Proc を作るブロックと `&blk`・`&p`、
  **Proc にとらえられる変数の判定（Prism の depth から、どの変数をセルで読み書きするか、Proc ごとにどの変数をとらえるか）** も含む。段階10から `&&`・`||`・`!`・`case/when` と、
  **複合代入の読み替え（`x op= e` → `x = x op e`、`x ||= e` → `x || (x = e)`、`x &&= e` → `x && (x = e)`。`a[i] op= e`・`o.x op= e` はレシーバと添字がローカル変数・`self`・int64 の中の Integer のリテラルのときだけ）** も含む。
  段階11から Range のリテラルと範囲のパターン、**`until` の読み替え（`until c ... end`・`b until c` → `while !c ... end`）** も含む。
  段階12から `return`（メソッドの本体と Proc の本体の中だけ読み、トップレベルと `initialize` の中は読まない判定を含む）も含む。
  段階14から、`initialize` の中で `&blk` に書いたブロックの `return` を読まない判定、`f(&proc { ... })` を読まない判定（`f { ... }` と同じ AST になるため）、
  Integer と Float の `truncate` も含む。段階15から、`begin … end while c`（Prism の `begin_modifier`）を `doWhile` に読むこと、
  **`begin … end until c` の読み替え（→ `doWhile body (!c)`）**、rescue / else / ensure のない `begin … end` を中の文の並びとして読むことも含む。
  段階16から、`initialize` の中（lambda の本体を除く）に書いた proc の `return` を読まない判定（段階14の `&blk` のブロックだけの判定を広げた）も含む。
  段階17から、Hash のリテラル（`=>` の組だけ）と引数が0か1つの `Hash.new` を `Expr.hash` に読むこと、`a[i] op= e` の添字に ASCII の String リテラルも受け付けること（`h["a"] += 1`）も含む。段階18から、`select`・`filter`・`reject`・`sum` のブロックつきの呼び出しと、`sum(s) { ... }` の引数を読むことも含む。段階19から、`count`・`min`・`max`・`sort` の呼び出しと、`count`・`inject`・`reduce` のブロックつきの呼び出し、`inject(init) { ... }` の引数を読むことも含む。段階20から、`each_with_index` のブロックつきの呼び出しを読むことも含む。段階21から、`inspect` の呼び出しを読むことも含む。段階29から、レシーバなしの `p(...)` を `Expr.pOut` に読むことも含む。段階34から、`<<`・`join`・`reverse`・`even?`・`odd?`・`zero?`・`abs`・`chr`・`ord`・`upcase`・`downcase`・`split`・`chars` の呼び出しを読むことも含む。段階35から、`upto`・`downto`・`each_char`・`each_slice` のブロックつきの呼び出しと、`upto(m)`・`downto(m)`・`each_slice(k)` の引数を読むことも含む。段階38から、識別子の名前の Symbol のリテラルと `when :a`、`to_sym`、トップレベルの定数の代入と読み出し（`A::B`・複合代入・クラス名を値として使う形は読まない判定を含む）、**多重代入を値を捨てる位置（最後でない文・トップレベルの文・ループの本体・値を捨てる位置の `if`・`case` の枝・`initialize` の本体・ブロックの値を使わない組み込みのブロック）でだけ読む判定**も含む（意味論は多重代入の値を nil にしているので、値を使う位置で読むと CRuby と食い違う）。段階39から、後ろの引数の既定値（既定値の式にブロック・制御の移動・例外を書かない判定を含む）、`is_a?`・`kind_of?`（組み込みのクラスとファイルで定義したクラスだけ）、`raise` の5つの形（組み込みの例外クラスだけ）、`begin`・メソッド・ブロックの本体の `rescue`・`ensure`（`else`・`retry` は段階41 から読む）、`x rescue y`、`message` の呼び出しを読むことも含む。段階40から、`class Integer`・`class Float`・`class String` を開く形（足せない名前と `def` だけの判定、開いたクラスの中でレシーバなしの組み込みのメソッドを `self.m` に読むこと）、`class C < P`（P がファイルで前に定義したクラスか例外クラスかの判定）、`super(args)`・`super` を `P#m(self, args)` の呼び出し（initialize の中では `%ctor = P#initialize(%ctor, args)`）に読むこと（P はクラスの定義から決める）、自前の例外クラスの `raise`・`rescue` を読むことも含む。段階41から、`rescue` の `else` の節と節の本体の `retry` を `rescue_ex` に読むこと（`retry` は rescue の節の本体の中だけ。ブロック・proc・メソッドの定義・while の条件の中は読まない判定を含む）、トップレベルの `C = Struct.new(:a, ...)`（`do ... end` の中の `def`）と `class C < Struct.new(:a, ...)` を Struct のクラスに読むこと（Symbol だけの引数・Struct がすでに持つメソッドの名前をメンバーにしない判定・本体にインスタンス変数と `initialize`・`to_s`・`inspect`・`to_a`・メンバーと同じ名前の `def` を書かない判定・Struct のクラスを継承しない判定を含む）も含む。段階42から、`C = Data.define(:a, ...)` と `class C < Data.define(:a, ...)` を Data のクラスに読むこと、Data のクラスの `C.new(a: e, ...)` をキーがメンバーの順のときだけ位置の引数に読むこと、`v.with(k: e, ...)` を Hash を1つ渡す `with` の呼び出しに読むこと、トップレベルの `module M`（`def` だけ。`def self.f`・インスタンス変数への代入・`M.new` を読まない判定を含む）と本体の `include M`（前に定義したモジュールだけ）を読むこと、モジュールのメソッドの中のレシーバなしの呼び出しを、モジュールとそれを include したクラスのメンバーの名前なら `self.m` に読むことも含む。段階43から、モジュールの `def self.f` を `smethods` に、`M.f(...)` とモジュールの関数の中のレシーバなしの呼び出し・`self.g` を `call "M.f"` に読むこと、**モジュールの本体の定数の代入をモジュールの定義の直後の文 `const_set "M::K"` に並べ替えて読むこと**（本体の `def` は評価で何も起こさないので順は結果に影響しない）、モジュールの中の `K` と外の `M::K` を `const "M::K"` に読むこと、`include Comparable` を書いたクラスがあるプログラムでだけ比べる演算子を `op_call` に読むこと（`def <=>`・`between?`・`clamp`・組み込みの `<=>` の呼び出しを読むこと、Comparable を include するクラスの継承・Struct や Data への include・`def <=>` のないクラスを読まない判定を含む）も含む。段階44から、`include Enumerable` を読むこと（継承・Struct や Data への include・`each` のないクラス・引数のある `each`・`yield` に値を2つ以上渡す `each` を読まない判定を含む。最後の2つは意味論の `ClassDef.enumerableOk` も同じものを断る）も含む。段階46から、Enumerable の本体の名前（`BUILTIN_ENUM_SENDS`）を組み込みの値へのレシーバつき・ブロックつきの呼び出し（引数も）として読むことも含む。段階48から、`x.chunk_while { ... }.to_a`・`x.slice_when { ... }.to_a` を内部のメソッド `x.%chunk_while { ... }`・`x.%slice_when { ... }` の
ブロックつきの呼び出しに読み替えること（`to_a` のない形と、ブロックの直下の `break`・`return` を読まない判定を含む）も含む。段階84から、**`x.step(to: e, by: s)`・`x.step(e, by: s)` のキーワード引数を、キーの Symbol と値を書いた順に並べた内部のメソッド `x.%step_kw(:to, e, :by, s)` に読むこと**（キーは `to`・`by` だけ。`step` を定義したプログラムでは読まない）も含む。段階47から、`zip`・`minmax`・`minmax_by` をその名前に足したことと、**ブロックの引数の入れ子の分解 `|(k, v), memo|` を、その位置の引数を `%d<i>` で受け取って本体の前に多重代入 `k, v = %d<i>` を置く形に読み替えること**（入れ子の中の入れ子・`*`・proc の引数の分解を読まない判定を含む）も含む。段階45から、Enumerable の `min_by`・`max_by`・`sort_by`・`group_by`・`tally`・`uniq`・`to_h`・`each_slice`・`each_cons`・`flat_map`・`collect_concat`・`reverse_each` をレシーバつきで呼べる名前にすること、`each_with_object`・`step` のブロックつきの呼び出しと引数を読むことも含む。段階33から、ファイルの中で `def` していないメソッドをレシーバなしで呼ぶ形（`format(...)`・`rand`・定義していない `foo`）を読まない判定も含む。それまでは読んで意味論が NoMethodError にしていたが、CRuby では Kernel のメソッドが動くか NameError になり食い違っていた。段階49から、レシーバなしの `print(...)` を `Expr.printOut` に、`format(fmt, ...)`・`sprintf(fmt, ...)` を `fmt.%format(...)` に、`printf(fmt, ...)` を `print(fmt.%format(...))` に、**文字列のリテラル `% 配列のリテラル` を `%format` の呼び出しに読むこと**（同じ名前のメソッドをファイルで定義していれば読み替えない判定と、引数なしの形を読まない判定を含む）も含む）、`SpinelRun.decodeProgram`（JSON → AST）、 段階50から、`x.chunk { ... }.to_a` を内部のメソッド `x.%chunk { ... }` のブロックつきの呼び出しに読み替えること（段階48 と同じ判定）、ブロックなしの `each`・`times`・`upto`・`downto`・`each_char`・`with_index` とブロックつきの `with_index(offset)` を組み込みのメソッドの呼び出しとして読むこと、`Enumerator.new` を読まない判定、`is_a?(Enumerator)` を読むことも含む。段階51から、レシーバつきの `next`・`peek`・`rewind` を読むこと、レシーバなしのブロックつきの `loop`（同じ名前のメソッドを定義していないとき）を、値を使わない位置なら内部のメソッド `%loop`、値を使う位置なら `%loop_v` のブロックつきの呼び出しに読み替えることも含む。段階60から、`.to_a` をすぐにつけない `x.chunk { |e| ... }`・`chunk_while`・`slice_when`（引数なし・ブロックリテラル・`&.` でない・同じ名前のメソッドをファイルで定義していない）を、ブロックを Proc にした `x.%chunk_e(proc { |e| ... })` などに読み替えること（ブロックの中の `return`・`break` を読まない判定を含む）も含む。2026-12-04 から、**レシーバなしの呼び出しの行き先を Ruby と食い違わせないための判定**（docs/decisions/2026-12-04-receiverless-calls.md）も含む: トップレベルの `def` の名前が、Object・Kernel・main がすでに持つ名前（生成物 `harness/core_methods.rb` の `CoreMethods::OBJECT`）でも、Ruby が値に暗黙に問い合わせる名前やキーワード（`TOP_RESERVED`）でもなく、メソッド名の形であること。`block_given?`・`proc`・`lambda` をクラス・モジュール・Struct・Data のメンバーに定義させないこと。self が main でないかもしれないところ（クラス・モジュールの本体、Struct.new・Data.define のブロック、そこからレシーバなしで呼ばれうるトップレベルのメソッド）では、レシーバなしの呼び出しをトップレベルのメソッドの呼び出しや Kernel の組み込み（`puts`・`p`・`print`・`format`・`sprintf`・`printf`・`raise`・`loop`・`block_given?`・`proc`・`lambda`）として読む前に、self のクラスが同じ名前の自前のメソッドを持ちうるか（このファイルのクラス・モジュールのメンバーと、`CoreMethods::SELF_CLASSES`）を確かめ、持ちうるなら読まないこと。これまでは確かめておらず、CRuby と意味論で行き先が食い違う形（トップレベルの `def puts`・`def to_ary`、Struct の本体から呼ぶトップレベルの `sum` など 21 通りを実測）を読んでいた。それに伴い、段階39・49・51 の「同じ名前のメソッドをファイルで定義していれば読み替えない」のうち、トップレベルに `print`・`format`・`sprintf`・`printf`・`raise`・`loop` を定義し直す形は読まなくなった（クラスのメンバーとモジュールの関数に定義する形は、これまでどおり読む）。規則が頼る表は `make check` の `tables-check` が CRuby・意味論と照合する（上の「テスト済み」）。「暗黙に問い合わせる名前」は実測に加えて CRuby 4.0.4 のソースからも確かめた（`harness/implicit_calls_source.rb`。CRuby の版を上げたときに手で流す）。トップレベルの def の名前の検査は、2026-12-04 から意味論の `runTop`（`topReservedNames`）にも入れたので、読み手が検査を落としても定理と意味論の実行結果は「意味論の対象外」になる（docs/decisions/2026-12-04-top-def-names.md）。段階81から、括弧の中に Range のリテラルだけがある式の `%`（`(a..b) % s`）を `step` の呼び出しに読むことも含む（ほかの値の `%` は今までどおり。docs/decisions/2026-12-04-arith-seq.md）。
  `spinel-sem lean-src`（AST → `lean/SpinelSem/FromRuby/*.lean` のソース）。
  `fib_rb_*` / `gcd_rb_*` / `Spinelean.*_rb` の定理は「生成した Lean の AST」についての定理なので、ここが間違うと別のプログラムについて述べていることになる。
  サブセット外の構文は `Unsupported` にするが、変換そのものの正しさは差分テスト（同じ JSON の読み込みを通した AST を CRuby / Spinel と突き合わせる）
  でしか確かめていない。生成物がいまの Ruby ファイルと一致することは `make check`（`ruby-lean`）が毎回確かめる
- **`spinel-sem`（`lean/SpinelRun.lean`）**: JSON の読み込みと、Lean コンパイラでコンパイルした評価器。
  差分テストで動くのはカーネルで検査した定義ではなくコンパイル結果なので、Lean コンパイラも信頼している
  （テストの根拠についてだけ。証明は `#eval` / コンパイラに依存しない）。
  2026-12-04 に足した `spinel-sem tables`（意味論の定義にある名前の表 `reservedMethodNames`・`builtinClassNames`・`structGenNames`・
  `openableClasses` と `builtinMethodNames`・`primEnumrNames`、名前の候補のうち `isExcClass` が例外クラスとするものを JSON で出す）は、
  `tables-check` が `harness/ast.rb` の表と照合するためだけに使う
- **`bin/spinelean`（段階22）**: spinelean のコマンド。`harness/ast.rb`・`spinel-sem lean-src` を呼んで `harness/targets.txt`・`FromRuby/*.lean` を作るほか、
  `spinel-sem lean-result`（評価器をコンパイルして実行した結果を Lean の項にする）で全体の出力の定理の右辺と fuel を決める。
  右辺が間違っていれば `lake build` の `decide +kernel` が失敗するので、定理の正しさについては信頼する基盤に入らない
  （入るのは、上の Ruby ソース → AST の変換だけ）。
  段階23 で足した、意味論の対象外・fuel 切れで止まったトップレベルの文の行を探す処理（先頭から k 個の文だけを実行する）は、
  利用者に場所を知らせるだけで、定理にも差分テストの判定にも使わない。
  段階24 で足した `harness/locate.rb`（意味論の AST に `puts` の印を入れたプログラムを意味論で実行し、
  印の並びからメソッドやブロックの中の止まった行と呼び出しの並びを組み立てる）も同じで、場所を知らせるためだけに使う。
  `harness/ast.rb` は変えず、`@trace` が立っているときだけ `SpinelAst` のメソッドを包むので、定理の対象の AST には印が入らない
  （`make ruby-lean` が生成物と Ruby ファイルの一致を検査する）
  段階27 で足した `spinel-sem lean-calls`（`def` の列と `puts f(リテラル, ...)` の列のプログラムで、トップレベルの呼び出しの引数と
  返す値を評価器で計算して Lean の項にする）も同じく、`--by-spec` の呼び出しの仕様（`CallSpecs`）の右辺を決めるだけ。
  値が間違っていれば、`CallSpecs` から全体の出力を示す `program_output_of_calls`（`callsProgramE_correct` で自動で証明）か、
  手で書く `CallSpecs` の証明が通らない。手で書く部分のひな形（`sorry` を含む）も定理の正しさには関わらない
  （`sorry` は `scripts/check-proofs.sh` と `bin/spinelean specs` が止める）
  段階28 で足した `spinel-sem lean-steps`（トップレベルの文を1つずつ意味論で実行し、文ごとの前後の状態・結果と、
  文の中の呼び出しの引数・結果を Lean の項にする）も同じく、`--by-spec` の文ごとの仕様（`Step<i>`・`Call<i>`）の右辺と、
  状態の項（`st<i>`）と、自動の証明に使う fuel を決めるだけ。項が間違っていれば、`topStep_of_eval`（`decide +kernel`）、
  `step<i>_of_call`、`program_output_of_steps`（`program_output_of_top` で自動で証明）か、手で書く証明のどれかが通らない。
  メソッドを呼ばない文かどうかの判定（深さ 0 の呼び出し先でも同じ結果になるか）も、どの証明の形を書くかを選ぶだけ。
  段階30 で `lean-steps` が `obj.f(...)`・`C.new(...)`・ブロックつきの呼び出しの文も呼び出しの形にした。どのメソッドを呼ぶかの判定
  （`userTarget`・`userBlockTarget`。`Eval.lean` にあるが意味論の定義には使わない）は、`step<i>_of_call` の証明の中で
  `decide` で確かめ、`dispatchO_of_userTarget`・`blockDispatchO_of_userBlockTarget` で意味論の `dispatchO`・`blockDispatchO` とつなぐので、
  信頼する基盤は増えていない
  段階31 で `lean-steps` が、呼び出しが式の中に入れ子になった文について、呼び出しを評価の順に並べた呼び出しごとの結果（`Call<i>_<j>`）と、
  それから文の仕様を示す証明の項（`topStep_of_*` の組み合わせ）を作るようにした。証明の項は Lean が確かめるので、
  項や判定（メソッドを呼ばない部分式かどうか、組み込みのメソッドかどうか）が間違っていれば `step<i>_of_calls` が通らないだけで、
  信頼する基盤は増えていない
  段階32 で、組み込みのメソッドへのブロックつきの呼び出し（`xs.each { ... }`）と `&` で Proc を渡す呼び出しにも広げた。
  組み込みのメソッドの計算は `lean-steps` が選んだ fuel の評価器で `decide +kernel` が計算し、`denote_of_eval`（証明済み）で
  十分大きい深さに広げる（`topStep_of_blockSend`）。fuel や結果の項が間違っていれば証明が通らないだけで、信頼する基盤は増えていない
  段階33 で足した `harness/spinelean_hints.rb`（読めないところの説明と書き換えの案、予約した名前のメンバーの指摘。予約した名前は `Eval.lean` から読む）と
  `harness/spinelean_survey.rb`（ふつうの Ruby のプログラムがどれだけ通るかの調査）も、利用者に知らせるだけで、定理にも差分テストの判定にも使わない。
  `SpinelAst.problems`（読めないところを全部集める）は `SpinelAst.program` と同じ読み方を文ごとに試すだけで、定理の対象の AST は `program` が作る
- **TLC**: nightly 2026-11-28 ビルドと CommunityModules 202611191749 を `tla/vendor/` の jar で固定し、
  `SHA256SUMS` で照合する（TLC の探索結果が正しいことは信頼している）
- **ランダム差分テストの「既知のバグ」の判定（`Fuzz::KNOWN_BUGS`）**: Spinel のバグを真似る書き換え（引数を右から評価、
  `/` `%` の右辺の定数式をラップアラウンドで畳み込む）をしたプログラムを Lean(spinel) で評価し、Spinel と一致したら既知扱いにする。
  段階22から、`nil % nil` などで右辺の nil を受け手より先に調べるバグ（`binop-nil-arg-checked-first`）を、右から評価したうえで右辺に `0 + t` を足して真似る。
  段階36から、Hash リテラルの値の呼び出しの最初の引数をキーより先に評価するバグ（`hash-literal-value-call-before-key`）も真似る。
  コンパイルエラーの分類（`COMPILE_BUGS`）には、ブロックの `break` を外す・入れ子の `b.call` の引数を 0 にする・`x op= a[i]` を `x = x op a[i]` にする書き換えも足した
  書き換えは診断用で意味論には入れない。書き換えが Spinel の本当のバグの形とずれていると、別のバグを既知として見逃しうる
- 現状 `make check` は、Lean のビルド、禁止構文と axiom の検査（文字の検査、全定数の検査 `scripts/AxiomAudit.lean`）、`harness/ast.rb` の表の照合（`tables-check`）、Ruby ファイルから生成した Lean の AST の鮮度、CRuby・Spinel・意味論の差分テスト、生成コードの検査、固定シードのランダム差分テスト、TLC の smoke 仕様を流す。
  CI（GitHub Actions）は使わず、ローカル実行が基本

## 証明の外にあるもの（今後）

- AST → Ruby ソース文字列化（Prism の再パースで検査している。証明はしない）
- `spinel-sem lean-src` の読める Lean のコード（`FromRuby/*.lean` の `Code` 名前空間）の出力は信頼する基盤に入らない。
  生成物の中で `denote call «m».body = Code.«m» call` を証明するので、翻訳と違うコードを出すとビルドが失敗する
- `spinel-sem gen` の AST → JSON（`encodeProgram`）。再パースの比較相手なので、ここが間違うと検査が素通りしうる
- Spinel のコンパイラとランタイム
