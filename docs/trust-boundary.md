# 信頼の境界

何が「証明済み」で、何が「テスト済み」で、何が「信頼する基盤」（TCB。定理の前提条件とは別のもの）かの一覧。信頼する基盤が増減したら更新する。

## 証明済み

`lean/SpinelSem/` の全ファイルのすべての定数が対象。許可する axiom は `propext` / `Classical.choice` / `Quot.sound` だけ。
`scripts/AxiomAudit.lean`（`make check` の `proofs`）が、`lean/SpinelSem/` の全ファイルの
すべての定数について、依存する公理がこの3つだけであること、`axiom`・`@[implemented_by]`・`@[extern]`・`unsafe` がないこと、
`opaque`（`partial def` を含む）が証明の外の表示用のものだけであることを確かめる（docs/decisions/2026-12-04-axiom-audit.md）。
手で並べた定理の一覧（`lean/Checks.lean` の `#print axioms`）は 2026-12-04 にやめた。一覧が受け持っていた「主要定理がなくなると気づく」役目は、
同じ検査が「凍結した主張（`Correct.lean` の引数のない `Prop`）のそれぞれに、それを型に持つ定理がある」ことを見て受け継ぐ
（docs/decisions/2026-12-04-remove-checks-lean.md）。

| 定理 | 内容 |
| --- | --- |
| `IntMode.check_spinel_eq_cruby` | int64 に収まる値なら、Spinel モードの演算結果の検査は CRuby モードと同じ |
| `evalLit_spinel_eq_cruby` | int64 に収まるリテラルなら、両モードで同じ値 |
| `IntMode.check_cruby` | CRuby モードの検査は失敗しない |
| `Value.truthy_eq_false_iff` | 偽になる値は false と nil だけ |

| `Examples.fact_wf` / `fibAcc_wf` / `altSquares_wf` | DSL の例が整形式（`decide +kernel`） |
| `Examples.fact_denote` | DSL で書いた階乗のモデルが素朴な階乗と一致する |

| **`codegen_correct_cruby : CodegenCorrectCRuby`** | 主要定理。整形式の `RecFn` から生成したプログラムを CRuby モードで評価すると、十分な fuel でモデルの値を1行出力して正常終了する |
| **`codegen_correct_spinel : CodegenCorrectSpinel`** | 主要定理。入力と途中の値がすべて int64 に収まる（`InRange`）なら、Spinel モードでも同じ |
| `RecFn.eval_body` / `RecFn.runProgram_correct` / `IExpr.eval_toExpr` ほか | 上の証明の部品（`CodegenLemmas.lean`、`CodegenProof.lean`） |
| **`codegen_correct : CodegenCorrect`** | 統一版の主要定理（`RecFn`、モードを引数にした形）。モード `m` の範囲の制限に収まる（`RecFn.InRangeIn`。CRuby は常に真、Spinel は Ruby と同じ順で評価して途中の値が int64 に収まる `InRangeLazy`）なら、`m` で評価するとモデルの値を出力して正常終了する。上の2本はこの系（`InRange → InRangeLazy`） |
| **`codegen_exact : CodegenExact`** | 統一版の境界の定理（`RecFn`）。入力と本体のリテラルが int64 に収まるとき、制限に収まるならモデルの値、収まらないなら出力なしの `RangeError` |
| `RecFn.denoteL_cruby` / `inRangeLazy_of_inRange` / `eval_bodyL` / `raise_body` / `IExpr.evalL_toExpr` / `IExpr.raiseL_toExpr` ほか | 上の証明の部品（`RecLazy.lean`） |
| `Examples.lazyRec_strict` / `lazyRec_codegen_spinel` | 正格版の `InRange` が必要条件でない例（使われない再帰の引数だけが溢れる）。`InRange` は偽、`InRangeLazy` は真で、生成した `lazy_rec(1, 2**40)` は Spinel モードで 1 を出力する |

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

| **`lift_method_correct : LiftMethodCorrect`** | 持ち上げの定理（BalasRuby 段階0）。Ruby のメソッド定義 `d` が `GenFn` に持ち上がる（`liftMethod d = some f`）なら、`def d ...; puts d(xs)` をモード `m` で評価すると、`Denotes` と `InRangeIn` のもとでモデルの値を出力して正常終了する |
| **`lift_program_correct : LiftProgramCorrect`** | 持ち上げの定理（プログラム全体）。`liftProgram p = some (f, calls)` なら、`p` は呼び出しごとのモデルの値を順に出力して正常終了する |
| `liftExpr_sound` / `liftMethod_sound` / `liftProgram_sound` | 持ち上げた結果を生成し直すと、元の AST とちょうど一致する（`f.codegen = d`）。持ち上げた関数は整形式 |
| `GenFn.call_evals` / `GenFn.runTop_calls` / `GenFn.programMany_correct` | `def f ...` に続く `puts f(...)` の列はモデルの値を順に出力する（`LiftProof.lean`） |
| `FromRuby.fib_lift` / `gcd_lift`（と `_program`） | `tests/programs/fib.rb` / `gcd.rb` から生成した AST は、`Examples.fib` / `Examples.gcd` にちょうど持ち上がる（`rfl`、カーネルで計算） |
| **`FromRuby.fib_rb_cruby` / `fib_rb_spinel` / `fib_rb_spinel_overflow`** | fib.rb の `fib` は、CRuby モードでどんな n でも、Spinel モードで n ≤ 92 なら `fibSpec n` を出力し、93 ≤ n なら出力なしの RangeError |
| **`FromRuby.gcd_rb_cruby` / `gcd_rb_spinel`** | gcd.rb の `gcd` は、非負の a, b（Spinel モードでは int64 に収まるもの）で `Nat.gcd a b` を出力する |
| **`FromRuby.fib_rb_program` / `gcd_rb_program`** | fib.rb / gcd.rb をそのまま実行すると、どちらのモードでも `6765` / `6`・`21` を出力して正常終了する |

| **`denote_correct_thm : DenoteCorrect`** | 新しい土台の一般の定理（BalasRuby 段階1、`DenoteProof.lean`）。fuel 切れでない結果 `r` について、「十分大きな fuel の評価器 `eval` の結果が `r`」⇔「十分大きな呼び出しの深さ・while の上限で、翻訳 `denote (table ms k) e` の結果が `r`」 |
| **`runDenote_correct_thm : RunDenoteCorrect`** | 同じことをプログラム全体（`runProgram` と `runDenote`）で言った形。Spinel の Bignum 昇格の後処理（`spinelPromotion`）も両側で同じ |
| `eval_mono` / `denote_of_eval` / `eval_of_denote` / `runDenote_correct` ほか | 上の証明の部品（`DenoteProof.lean`）。`RubyM` のモナドの法則（`RubyM.lean`） |
| `runProgram_of_noWhile` / `GenFn.program_noWhile` ほか | `while` を含まないプログラムでは `runProgram` の後処理は何もしない。DSL から生成したプログラムは `while` を含まない（`NoWhile.lean`）ので、凍結済みの主張の意味は変わらない |
| `FromRuby.*.Code.«m_eq»` | 生成した読める Lean のコード（do 記法）は、翻訳 `denote call «m».body` とちょうど同じ（生成物の中で `simp` で証明） |
| `whileM_inv_eq` / `table_call_pure` / `callsProgram_correct` ほか | 仕様を証明するための補題（`RubyMLemmas.lean`）。while の不変条件、メソッド呼び出し、`def` と `puts` の列のプログラム |
| **`Specs.Fib.fib_rb_cruby` / `fib_rb_spinel` / `fib_rb_spinel_overflow` / `fib_rb_program` / `Specs.Gcd.gcd_rb_cruby` / `gcd_rb_spinel` / `gcd_rb_program`** | 段階0の同名の7本を、持ち上げ（`GenFn`）を使わずに新しい土台から証明したもの。主張（型）が段階0とちょうど同じことを `rfl` で確かめている |
| **`Specs.Prime.prime_rb` / `prime_rb_program`** | prime.rb の `prime?(n)` は、CRuby モードでどんな n でも、Spinel モードで n ≤ 2^62 なら「n が素数か」（`IsPrime`、Mathlib なしで定義）を出力する。while の不変条件で証明 |
| **`Specs.Collatz.collatz_rb` / `collatz_rb_program`** | collatz.rb の `collatz(n)` は、`CollatzSteps B n K`（n から 1 まで K 手、途中の値は B 以下）なら K を出力する（Spinel モードでは `3B + 1` と K が int64 に収まること）。停止は前提に置く |
| **`Specs.EvenOdd.even_rb` / `evenOdd_rb_program`** | even_odd.rb の相互再帰 `even?` / `odd?`。int64 に収まる非負の n で `even?(n)` は「n が偶数か」を出力する |

| `strToI_toString_nat` | 段階2（不変な String、`docs/decisions/2026-11-30-string.md`）。0 以上の n の `to_s` を `String#to_i` で読むと n（Spinel モードは int64 に収まるとき） |
| `putsLine_toString_nat` / `isAscii_toString_nat` / `strIndex_of_lt` / `evalBinOp_mod_nat` / `evalBinOp_div_nat` ほか | String を使う仕様の証明の補題（`StringLemmas.lean`）。simp の集合 `rubym`（`SimpAttr.lean`）に入れる |
| `callProgram_correct` / `callsProgramE_correct` | 「`def` の列と、出力をするメソッドの呼び出し1つ」「`def` の列と、引数が文字列リテラルなどの `puts f(...)` の列」のプログラムの実行結果を、一般の定理から出す |
| **`Specs.FizzBuzz.fizzbuzz_rb` / `fizzbuzz_rb_program`** | fizzbuzz.rb の `fizzbuzz_upto(n)` は 1〜n の FizzBuzz（`fizzSpec`）を1行ずつ出力して正常終了する（CRuby モードではどんな n でも、Spinel モードは n + 1 ≤ int64Max）。fizzbuzz.rb そのものは 1〜20 の出力 |
| **`Specs.DigitsStr.digits_str_rb`** | digits_str.rb の再帰の `digits_str(n)` は、0 以上の n（Spinel モードは int64 に収まる）で `n.to_s` と同じ文字列を出力する |
| **`Specs.Palindrome.reverse_rb` / `palindrome_rb` / `palindrome_rb_program`** | palindrome.rb の `reverse(s)` は s を逆にした文字列を返し（改行で始まらない ASCII の s で、そのまま出力）、`palindrome?(s)` は「逆にしても同じか」を出力する |
| **`to_s_to_i_rb`** | `puts n.to_s.to_i` は 0 以上の n を出力する |
| `table_reader` / `dispatch_reader` / `newObj_of_body` / `putsProgram_correct` ほか | 段階3（値オブジェクト、`docs/decisions/2026-11-30-value-object.md`）の仕様の証明の補題（`ObjectLemmas.lean`）。`attr_reader` の呼び出し、`C.new` の結果、`def` とクラスの定義と `puts` 1つのプログラム |
| **`Specs.LinkedList.list_length_append_rb` / `show_reverse_rb` / `linked_list_rb_program`** | linked_list.rb の不変な連結リスト。`list_length(append(range_list(n), range_list(p)))` は n + p、`show(reverse(range_list(n)))` は 1〜n を順に出力する（Spinel モードは int64 に収まるとき）。ファイル全体の出力は両モードで証明 |
| **`Specs.Frac.fracNorm_spec` / `fracAdd_spec` / `fracMul_spec` / `fraction_add_rb`** | fraction.rb の分数。`Fraction.new(n, d)`・`add`・`mul` の結果はいつも既約で分母は正、値は元の分数・和・積に等しい。`Fraction.new(n1, d1).add(Fraction.new(n2, d2)).show` の出力（Spinel モードは入力の絶対値が 2^31 - 1 以下） |
| `arr_size_run` / `arr_set_run` / `arrGet_set_ne` / `each_arr_inv` / `runProgram_of_fuel` ほか | 段階4（ヒープ・Array・ブロック、`docs/decisions/2026-11-30-heap-array-block.md`）の仕様の証明の補題（`HeapLemmas.lean`）。分離論理は使わず、ヒープの番地と中身をそのまま書く |
| **`Specs.BinarySearch.bsearch_call` / `program_output`** | binary_search.rb の `bsearch(a, x)` は、整列済みの整数の配列で x の最初の位置か、なければ -1 を返し、ヒープも出力も変えない（Spinel モードは長さが 2^62 以下）。ファイル全体の出力は両モードで証明 |
| **`Specs.InsertionSort.insertion_sort_spec` / `program_output`** | insertion_sort.rb の `insertion_sort(a)` は、配列をその場で整列済みかつ元の要素の並べ替え（`List.Perm`）にし、ほかの番地を変えない。ファイル全体の出力は両モードで証明 |
| `table_block_call` / `sendBlock_obj` / `callBlockO_ok` / `yieldM_run` / `yieldBlkO_cons` / `lookup_set_ne` ほか | 段階5（yield、`docs/decisions/2026-11-30-yield.md`）の仕様の証明の補題（`YieldLemmas.lean`）。ブロックを渡す呼び出し、`yield`、呼び出し元の変数を積む `frames` |
| **`Specs.Bag.bag_each` / `bag_inject` / `bag_sum` / `bag_each_no_block` / `program_output`** | bag.rb の `Bag`（`each` と `inject` を `yield` で自作した袋のクラス）。`each` はブロックについての不変条件から繰り返し全体の結果を出す高階の仕様、`inject` はブロックが関数 `g` のようにふるまうなら `foldl g`、`sum` は要素の和（途中の和が Integer の範囲に収まるとき）。ブロックなしの `each` は LocalJumpError。ファイル全体の出力は両モードで証明 |
| `floatLitM_run` / `evalBinOp_ff_add` / `evalBinOp_if_sub` / `dispatch_float` / `RunResult.ext'` ほか | 段階6（Float、`docs/decisions/2026-11-30-float.md`）の仕様の証明の補題（`FloatLemmas.lean`）。Float の四則演算・Integer との混ざった演算・`to_f` の書き換え |
| **`Specs.NewtonSqrt.newton_call` / `newton_9` / `newton_2_fixed` / `newton_2_not_sqrt` / `program_output`** | newton_sqrt.rb の `sqrt_newton(a, n)` は、どの Float `a` でも IEEE の演算の列 `newtonIter a n` を返す（両モードで同じ値）。9.0 では正しく丸めた平方根に着き、2.0 では正しく丸めた平方根のちょうど1つ下の値で止まる（`decide +kernel`）。ファイル全体の出力は両モードで証明 |
| **`Specs.Stats.average_call` / `variance_call` / `program_output`** | stats.rb の `average(xs)` は整数の和を Float にして要素数で割った値、`variance(xs)` は平均との差の2乗を順に足して要素数で割った値を返す（途中の和が Integer の範囲に収まるとき）。ファイル全体の出力は両モードで証明 |
| `floatMod_of_ne` / `evalBinOp_ff_mod_of` / `evalBinOp_if_mod_of` / `evalSend_float_round` ほか | 段階9（Float の `%` と `round(n)`、`docs/decisions/2026-11-30-float-mod-round.md`）の仕様の証明の補題（`FloatModLemmas.lean`）。右辺が 0 でも NaN でもない `%` は fmod と符号の合わせで値を返す |
| **`Specs.Angle.normalize_call` / `normalize_int_call` / `angle_diff_call` / `show_fixed_call` / `floatRoundN_cruby_pos` / `normalize_tiny_neg` / `normalize_neg_720` / `round_1005` / `round_1005_naive` / `program_output`** | angle.rb。`normalize_deg(a)` はどの Float / Integer でも `fmod(a, 360.0)` と符号の合わせ（モードごと）を返し、`angle_diff(a, b)` はその差を (-180, 180] の側へ寄せた値、`show_fixed(x, n)` は `x.round(n).to_s`。`-1.0e-14` の正規化は `360.0`、`-720` は `-0.0`、`1.005.round(2)` は `1.01`（補正なしなら `1.0`）（`decide +kernel`）。ファイル全体の出力は両モードで証明 |
| `andM_run` / `orM_run` / `caseM_run` / `caseSelect_cons` / `patsMatch_int_int` / `patsMatch_str_str` / `bindO_ite` ほか | 段階10（`&&`・`||`・`!`・`case/when`、`docs/decisions/2026-12-01-logic-case.md`）の仕様の証明の補題（`LogicLemmas.lean`）。Integer と String のリテラルのパターンの照合は等しさそのもの |
| **`Specs.Calendar.leap_call` / `common_year_call` / `days_call` / `day_of_year_call` / `count_vowels_call` / `calendar_rb_program` / `calendar_rb_output`** | calendar.rb。0 以上のどんな y でも `leap?(y)` はうるう年の仕様、`days_in_month(y, m)` は月の日数（1〜12 月以外は 0）、`day_of_year(y, m, d)` は `d + daysBefore y m`（Spinel モードでは d + 31m ≤ int64Max）、`count_vowels(s)` は母音の数（Spinel モードでは長さが int64 に収まる）。ファイル全体の出力は両モードで証明 |
| `rangeM_run` / `patsMatch_int_range_incl` / `patsMatch_int_range_excl` / `evalSend_range_include` / `blockLoop_range_inv` / `each_range_inv` / `table_call_pure'` ほか | 段階11（Range・範囲のパターン・until、`docs/decisions/2026-12-01-range-until.md`）の仕様の証明の補題（`RangeLemmas.lean`）。Integer の値と範囲のパターンの照合は `lo ≤ v ∧ v ≤ hi`（`...` は `v < hi`）、`(a..b).each` は i 回目にブロックへ `a + i` を渡す繰り返しの不変条件 |
| **`Specs.Grades.grade_call` / `valid_call` / `clamp_call` / `range_sum_call` / `rangeSum_formula` / `digits_call` / `round_up10_call` / `grades_rb_program` / `grades_rb_output`** | grades.rb。どんな Integer でも `grade(x)` は範囲のパターンの成績（範囲の外は "invalid"）、`valid?(x)` は `0 ≤ x ≤ 100`、`clamp(x)`（修飾子の if・unless）は 0〜100 に丸めた値。`range_sum(a, b)`（`(a..b).each`）は a から b までの和で、`2 × 和 = (a + b)(b - a + 1)`（Spinel モードでは a ≥ 0 で和が int64 に収まる）。`digits(n)`（until）は 0 以上の n の10進の桁数、`round_up10(n)`（修飾子の while）は n 以上の最小の 10 の倍数（Spinel モードでは n + 9 が int64 に収まる）。ファイル全体の出力は両モードで証明 |
| `table_call_ret` / `table_call_ret_pure` / `blockLoop_range_stop` / `each_range_stop` / `returnM_run` ほか | 段階12（メソッドからの return、`docs/decisions/2026-12-01-return.md`）の仕様の証明の補題（`ReturnLemmas.lean`）。`return v` で止まった本体は、呼び出しとしては値 v の正常な戻りになる。`(a..b).each` のブロックが j 回目に止まる繰り返し |
| **`Specs.EarlyReturn.sign_call` / `double_positive_call` / `isqrt_call` / `isqrtSpec_spec` / `IsIsqrt.unique` / `first_multiple_call` / `early_return_rb_program` / `early_return_rb_output`** | early_return.rb。どんな Integer でも `sign(x)`（ガード節の return）は符号、`double_positive(x)`（値なしの return）は正なら 2x でそれ以外は nil（Spinel モードでは 2x が int64 に収まる）、`isqrt(n)`（`while true` の中の return）は `r² ≤ max n 0 < (r + 1)²` を満たすただ1つの r（Spinel モードでは n ≤ 2⁶² - 1）、`first_multiple(a, b, k)`（`(a..b).each` のブロックの中の return）は k > 0 のとき a 以上 b 以下で最初の k の倍数か nil。ファイル全体の出力は両モードで証明 |
| `yieldBlkO_ret` / `callBlockO_retOut` / `homeO_brkProc` / `table_proc_call_brk` / `table_procArg_call_error` / `intRoundN_neg` / `ceil_sub_floor_two` ほか | 段階14（ブロックの中の return・proc の break / return・Integer の桁数つきの丸め、`docs/decisions/2026-12-01-block-return.md`）の補題（`BlockReturnLemmas.lean`）。`yield` で呼ばれたブロックの `return v` は `retOut` で伝わり、ブロックを渡した呼び出しが `return v` に戻す。`&blk` に渡したブロックの `break v` は、そのブロックを書いた呼び出しの値になる |
| `doWhileM_of_inv` / `doWhileM_inv_eq` / `doWhileM_once` / `doWhileM_of_body_brk` / `doWhileM_of_body_ok` | 段階15（`begin … end while` / `until`、`docs/decisions/2026-12-01-do-while-round15.md`）の補題（`DoWhileLemmas.lean`）。不変条件を本体の直前の状態に置く繰り返しの推論と、条件がはじめから偽でも本体が1回実行されること |
| **`Specs.DoWhile.num_digits_call` / `num_digits_eq_digits` / `popcount_call` / `at_least_once_call` / `program_output`** | do_while.rb。0 以上のどんな n でも `num_digits(n)`（`begin … end while`）は10進の桁数（0 も 1 桁）で、段階11の `until` で書いた `digits(n)` と同じ値、`popcount(n)`（`begin … end until`）は 2 進で 1 の桁の数、どんな Integer でも `at_least_once(n)` は `max n 1`（Spinel モードでは n が int64 に収まる）。ファイル全体の出力は両モードで証明 |
| **`Specs.FloatRound15.round15_10_6` / `round15_cruby_double_rounding` / `round15_spinel_out_of_model` / `program_output_cruby`**、`Specs.Angle.floatRoundN_cruby_pos_all` | 15 桁以上の `Float#round(n)`（段階15）。CRuby モードの `10.6.round(15)` は `10.6`、`-10.184399793733979.round(15)` は CRuby の計算の手順どおり `-10.18439979373398`（もとの値と違う）、Spinel モードは対象外。float_round_digits15.rb 全体の出力は CRuby モードで証明。CRuby モードの正の桁数の `round(n)` はどの Float でも Float を返す（段階9の 1 ≦ n ≦ 14 の主張はその系） |
| `table_call_home` / `table_call_home_ok` / `table_call_home_retHome` / `table_proc_call_ret` / `procRetErr_home`、`RecFn.codegen_noProcRet` / `GenFn.codegen_noProcRet` | 段階16（作ったメソッドが動いている間の proc の `return`、`docs/decisions/2026-12-01-proc-return-home.md`）の補題（`ProcReturnLemmas.lean`・`NoWhile.lean`）。本体に `return` を含む proc を書いたメソッドの呼び出しは、ヒープに呼び出しの印を置いて本体を実行し、その印への proc の `return v` を値 v にする。DSL から生成したメソッドは印を置かない |
| **`Specs.ProcReturnGuard.checked_sum_call` / `first_square_at_least_spec`（`_found`・`_missing`）/ `program_output`** | proc の `return` で作ったメソッドから戻る（段階16）。`checked_sum(a, b)` は a か b が負なら `check` の中の `return -1` で -1、そうでなければ `a + b`。`first_square_at_least(n, t)` は、`run_check` に渡して呼ばせた `found` の `return x` が `run_check` を通り抜けて、x² ≥ t になる最初の x を返す（なければ -1）。proc_return_guard.rb 全体の出力は両モードで証明（最後は作ったメソッドが終わった proc を呼ぶので LocalJumpError） |
| `dispatch_hash` / `sendBlock_hash` / `hashLit_run` / `hash_get` / `hash_set` / `hash_key` / `hashIterSet_back` / `blockLoop_hash_inv` / `each_hash_inv` / `lookup_intEntries` | 段階17（Integer・String をキーにした Hash、`docs/decisions/2026-12-01-hash.md`）の補題（`HashLemmas.lean`）。Hash へのメソッド呼び出しは組み込みのメソッド、`Hash.new(d)` はヒープの末尾に置く、`h[k]`・`h[k] = v`・`key?` の値、`h.each { \|k, v\| ... }` を組ごとの不変条件で示す規則 |
| **`Specs.Tally.tally_call` / `total_call` / `total_tally` / `count_of_call` / `program_output`**（`tallyList_good` / `cnt_le` も） | Hash を使うプログラム（段階17）。`tally(xs)` は新しい Hash（組は最初に出てきた順のキーと回数 `tallyList xs`、既定値 0）を返す。`total(h)` は値の合計を返して状態を変えない。`total(tally(xs))` は要素の数。`count_of(h, x, d)` はキーがあれば値、なければ d。tally.rb 全体の出力は両モードで証明（最後の `fetch` は KeyError） |
| `sumInts_ints` / `select_arr_pure` / `reject_arr_pure` / `sum_arr_pure` / `select_hash_pure` / `sum_hash_pure` / `rangeSumE_one` ほか | 段階18（map・select・reject・sum、`docs/decisions/2026-12-01-map-select-sum.md`）の補題（`EnumLemmas.lean`）。状態を変えないブロックなら、`select`・`reject` は Lean の `List.filter`、ブロックつきの `sum` はブロックの値を足した値（途中の和が収まるとき）、`(1..n).sum` は n(n+1)/2 |
| **`Specs.EnumStats.sum_squares_call` / `at_least_call` / `below_call` / `at_least_below_sum` / `total_at_least_call` / `triangle_call` / `program_output`** | map・select・reject・sum を使うプログラム（段階18）。`sum_squares(xs)` は二乗の和、`at_least`・`below` は t 以上・t 未満の要素の新しい配列（2つの和を足すと元の和）、`total_at_least(h, t)` は値が t 以上の組の値の合計、`triangle(n)` は n(n+1)/2。enum_stats.rb 全体の出力は両モードで証明 |
| `intSort_perm` / `intSort_sorted` / `le_foldl_max` / `foldl_min_le` / `count_arr_pure` / `injFold_snoc` / `injectO_pure` / `arr_sort_run` ほか | 段階19（count・min・max・sort・inject、`docs/decisions/2026-12-01-count-sort-inject.md`）の補題（`FoldLemmas.lean`）。`sort` の並べ方は小さい順で元の並べ替え、`max`・`min` は要素のどれかで全要素以上（以下）、状態を変えないブロックの `count { }` は `List.countP`、`inject` は左からの畳み込み |
| **`Specs.FoldStats.count_at_least_call` / `spread_call` / `median_call` / `median_mem` / `median_sorted` / `fact_call` / `my_max_call` / `my_max_eq_max` / `program_output`** | count・min・max・sort・inject を使うプログラム（段階19）。`count_at_least(xs, t)` は t 以上の要素の数、`spread(xs)` は最大と最小の差、`median(xs)` は並べた配列の真ん中（xs の要素）、`fact(n)` は n の階乗、`my_max(xs)`（inject で書いた最大値）は組み込みの `xs.max` と同じ値。fold_stats.rb 全体の出力は両モードで証明 |
| `blockLoop_idx_arr_inv` / `each_with_index_arr_inv` / `blockLoop_idx_arr_stop` / `each_with_index_arr_stop` / `idxSum_take_succ` | 段階20（each_with_index・Hash の puts・Float の sum、`docs/decisions/2026-12-01-each-with-index.md`）の補題（`IndexLemmas.lean`）。配列の `each_with_index` の繰り返しの不変条件（各回のブロックに要素と添字が渡る）と、`j` 回目のブロックが（`return` などで）止まる形 |
| **`Specs.IndexStats.even_pos_sum_call` / `weighted_sum_call` / `index_at_least_call` / `program_output`** | each_with_index を使うプログラム（段階20）。`even_pos_sum(xs)` は添字が偶数の位置の要素の和、`weighted_sum(xs)` は `Σ xs[i] * i`、`index_at_least(xs, t)` はブロックの `return` で t 以上の最初の添字（`List.findIdx?`、なければ nil）を返す。index_stats.rb 全体の出力（`{3 => 0, 1 => 3, ...}` の Hash の `puts` と、Float の `sum` の 0.6 を含む）は両モードで証明 |
| `inspectV_ints` / `inspectV_rows` / `inspectTop_ints` / `inspectTop_rows` / `putsLinesV_ints` / `putsLinesV_rows` / `putsLinesTop_ints` / `putsLinesTop_rows` / `arr_to_s_run` / `puts_arr_run` ほか | 段階21（配列と入れ子のコレクションの表示、`docs/decisions/2026-12-01-show-collections.md`）の補題（`ShowLemmas.lean`）。整数の配列と、整数の配列を並べた配列（行の配列）の `inspect`（`[[1, 2], [3]]`）と、`puts` で出す行（入れ子を平らにした1要素1行） |
| **`Specs.ShowTable.show_ints_call` / `show_rows_call` / `dump_ints_call` / `dump_rows_call` / `program_output`** | 配列を表示するプログラム（段階21）。`show(xs)`（`xs.to_s`）は整数の配列なら `[x1, x2]`、行の配列なら入れ子の表示を返し、状態を変えない。`dump(xs)`（`puts xs; xs.size`）は入れ子を平らにして整数を1つ1行で出し、要素の数を返す。show_table.rb 全体の出力（掛け算の表の `to_s`・`puts`・式展開と、配列と Hash を値に持つ Hash の `puts`）は両モードで証明 |
| `RunResult.eq_of_parts` / `program_output_of_run` | 段階22（`bin/balas`、`docs/decisions/2026-12-01-balas-cli.md`）の補題（`SpecSupport.lean`）。決めた fuel で計算した stdout と止まった理由（fuel 切れでない）から、十分大きいすべての fuel での `runProgram` の結果を出す。`bin/balas add` が作るファイル全体の出力の定理が使う |
| **`Specs.Sieve.program_output`** | `bin/balas add` で定理の対象にした sieve.rb（エラトステネスのふるい、段階22）。ファイル全体の出力（両モード。`decide +kernel`） |
| **`Specs.<Module>.program_output`**（`harness/targets.txt` の全対象。float_round_digits15.rb は `program_output_cruby`、fib.rb は `ProgramOutput` の主張を、段階27 で `bin/balas` が作る `program_output_of_calls`（呼び出しの仕様 `CallSpecs` から全体の出力）と手で書いた `call_specs`（`fib_call` から）で証明） | 段階25 で、既存の `*Examples.lean` の定理を Ruby のファイルごとの `Specs/<Module>.lean` に移し、どの対象にも `bin/balas` が作る全体の出力の定理をそろえた。評価器で計算して `decide +kernel` で示していた全体の出力の定理（`*_rb_program` のうちメソッドの仕様を使わないもの）は、同じ主張の `program_output` に置き換えた。生成部分が Ruby のファイルと一致することは `bin/balas specs`（`make check`）が確かめる（証明の外の道具。定理そのものは Lean が確かめる） |
| `eval_pOut` / `denote_pOut` | 段階29（`p`、`docs/decisions/2026-12-01-p.md`）で `Expr.pOut` を足したときの、評価器と翻訳の1段の形（`DenoteProof.lean`）。凍結した `DenoteCorrect` / `RunDenoteCorrect` は主張を変えず、`puts` と同じ形の場合を足して通した |
| `pM_run` / `pM_nil_run` / `pM_one_run` / `pM_int_run` / `pM_str_run` / `pM_many_run` / `pM_outOfModel` / `inspectTop_of_scalar` ほか | 段階29 の補題（`PLemmas.lean`）。`p` は各引数の `inspect` を1行ずつ出し、引数なしなら nil、1つならその値（同じ参照）、2つ以上なら新しい配列を返す。`inspect` が定まらない値があれば何も出さずに対象外 |
| **`Specs.PTrace.tri_call` / `tri_value` / `program_output`** | `p` でデバッグ出力しながら計算するプログラム（段階29）。`tri(n)`（`p(n + tri(n - 1))`）は値が 1 + ... + n（2 倍が n(n+1)）で、途中の和を小さい方から1行ずつ出し、ほかの状態を変えない（CRuby モードはどんな n でも、Spinel モードは n ≤ 10⁶）。p_trace.rb 全体の出力（`p "tri", tri(2)` の配列の値を含む）は両モードで証明 |
| `reduceStrLitEq` | 段階34（`docs/decisions/2026-12-01-common-builtins.md`）の simp の手続き（`StrLitSimp.lean`）。文字列リテラルどうしの等式を `True`・`False` に書き換え、証明の項は `decide`（カーネルが計算する。`native_decide` ではない）なので信頼する基盤は増えない。`dispatch_str` などの前提 `(f = "split") = False` を `simp only [rubym]` が示すために使う |
| `evalSend_even` / `evalSend_odd` / `evalSend_abs` / `evalSend_chr` / `evalSend_upcase` / `evalSend_ord` / `evalBinOp_str_mul` / `dispatch_split` / `dispatch_chars` / `arr_shovel_run` / `arr_first_run` / `arr_include_ints_run` / `arr_join_run` / `charsHas_iff` / `strChars_join` / `strSplit_words` / `countEqE_ints` ほか | 段階34 の補題（`BuiltinLemmas.lean`）。よく使う組み込みメソッドを状態に当てた形と、仕様に使う性質（`include?` は「続けて現れる」こと、`chars` をつなぐと元に戻る、引数なしの `split` の単語は空でなく空白を含まない、整数・文字列の配列の `include?(x)` は `x ∈ xs`） |
| `upto_inv` / `downto_inv` / `each_char_inv` / `each_slice_inv` / `each_slice_nonpos` / `blockLoop_down_inv` / `blockLoop_char_inv` / `blockLoop_slice_inv` / `sliceAt_join` / `sliceAt_length` / `sendBlock_str` ほか | 段階35 の補題（`BlockBuiltinLemmas.lean`）。ブロックつきの `upto`・`downto`・`each_char`・`each_slice` の繰り返しの不変条件（`each_range_inv` と同じ形）と、`each_slice` で分けた部分をつなぐと元に戻ること |
| `sliceBlk_congr` / `sliceBlk_eventually` / `eachSliceO_congr` / `eachSliceO_eventually` | 段階35 の `DenoteProof.lean` の補題。`blockSendO_congr`・`blockSendO_eventually`（fuel を増やしても結果が変わらない）に `each_slice` の場合を足すためのもの。凍結した主張は変えていない |
| **`Specs.BlockTools.sum_upto_call` / `sum_downto_call` / `downSum_eq_rangeSum` / `count_char_call` / `count_slices_call` / `program_output`** | ブロックつきの組み込みメソッドを使うプログラム（段階35）。`sum_upto(a, b)` は `upto` で `a + ... + b`（`rangeSum a b`）を、`sum_downto(a, b)` は `downto` で同じ和を逆から足して返し（`downSum a b = rangeSum b a`）、`count_char(str, ch)` は `each_char` で `ch` の数を、`count_slices(xs, k)` は `each_slice(k)` で分けた数 `sliceLen` を返す（分けた配列はヒープの末尾に置かれる）。block_tools.rb 全体の出力（両モード。`decide +kernel`） |
| **`Specs.WordTools.palindrome_call` / `parity_call` / `count_words_call` / `count_words_words` / `evens_call` / `program_output`** | よく使う組み込みメソッドを使うプログラム（段階34）。`palindrome?(s)` は ASCII の `s` を小文字にして逆から読んでも同じかを返し、`parity(n)` は `n % 2 = 0` で `"even"`・`"odd"` を返し、`count_words(text)` は空白で分けた単語の数を返して `split` の配列をヒープの末尾に置き、`evens(xs)` は整数の配列の偶数だけを順に `<<` で集めた新しい配列を返す。word_tools.rb 全体の出力（両モード。`decide +kernel`） |
| `eval_constSet` / `eval_masgn` / `denote_sym` / `denote_const` / `denote_constSet` / `denote_masgn` | 段階38（`docs/decisions/2026-12-02-symbol-const-masgn.md`）で `Expr.sym`・`const`・`constSet`・`masgn` を足したときの、評価器と翻訳の1段の形（`DenoteProof.lean`）。凍結した `DenoteCorrect`・`RunDenoteCorrect` の主張は変えず、帰納法の3か所に場合を足した |
| `symLit_run` / `evalBinOp_eq_sym` / `evalBinOp_ne_sym` / `patsMatch_sym_sym` / `constM_run` / `constSetM_run` / `constGet_append_of_some` / `constGet_append_const` / `masgnLoop_vars` / `masgnM_vars` / `masgnM_var2` / `masgnM_vars_arr` | 段階38 の補題（`SymConstLemmas.lean`）。Symbol のリテラルと `==`・`!=`・`when :a`、定数の読み書き（ヒープの末尾に足した定数は後から読める）、左辺がローカル変数だけの多重代入（右辺が値の並びのときと配列1つのとき）を状態に当てた形 |
| **`Specs.LightFib.next_light_call` / `cycle_call` / `cycle_three` / `fib_pair_call` / `fib_pair_cruby` / `program_output`** | Symbol・定数・多重代入を使うプログラム（段階38、light_fib.rb）。`next_light(s)` は信号の Symbol を次に進め（`nextLight`）、`cycle(s, n)` は `while` で `n` 回進めた `lightN n s` を返し、`fib_pair(n)` は `a, b = b, a + b` の多重代入で `fibN n` を返す（Spinel モードは途中の値が範囲に入る前提、CRuby モードは前提なし）。定数 `STEPS` を読む呼び出しを含む light_fib.rb 全体の出力（両モード。`decide +kernel`） |
| `conv_of_excO` / `excO_congr` / `excO_eventually` / `conv_of_rescueO` / `rescueO_congr` / `rescueO_eventually` / `conv_of_ensureO` / `ensureO_congr` / `ensureO_eventually` / `eval_isA` / `eval_raiseC` / `eval_raiseV` / `eval_rescue` / `eval_ensure` / `denote_isA` / `denote_raiseC` / `denote_raiseV` / `denote_rescue` / `denote_ensure` | 段階39（`docs/decisions/2026-12-02-raise-rescue-defaults.md`）で `Expr.isA`・`raiseC`・`raiseV`・`rescue`・`ensure`、既定引数、例外で呼び出しを抜けるときに変数を戻す包み `excO` を足したときの、評価器と翻訳の一致の部品（`DenoteProof.lean`）。凍結した `DenoteCorrect`・`RunDenoteCorrect` の主張は変えず、帰納法の3か所に場合を足した |
| `isAM_run` / `raiseCM_str` / `raiseVM_str` / `raiseVM_exc` / `rescueM_ok` / `rescueM_uncaught` / `rescueM_caught` / `rescueM_caught_var` / `ensureM_ok` / `ensureM_exc` / `negM_run` | 段階39 の補題（`ExcLemmas.lean`）。`is_a?`・`raise` の値、本体が正常に終わる・捕まえない例外・節が捕まえる例外（変数なしと `=> e`）の rescue、本体が正常に終わる・例外で止まる ensure、`-x` を状態に当てた形 |
| **`Specs.IntGcd.int_gcd_call` / `int_gcd_type_error` / `int_lcm_call` / `int_gcd_loop` / `program_output`** | Spinel の `builtins/integer.rb` の `Integer#gcd`・`lcm`・`gcdlcm` を受け手を第1引数にして書き写したプログラム（段階39、int_gcd.rb）。整数 x, y について `int_gcd(x, y)` は `Int.gcd x y`、`int_lcm(x, y)` は `Int.lcm x y` を返し（\|x\|・\|y\| と lcm がモードの範囲に入り、\|y\| が while の上限より小さい前提）、`is_a?(Integer)` が偽の y では TypeError「not an integer」で止まる。`rescue => e` と `e.message` を含む int_gcd.rb 全体の出力（両モード。`decide +kernel`） |
| `primSendO_congr` / `primSendO_eventually` / `dispatchO_int_open` / `dispatch_int_open` / `isAVH_reserved` / `isAVH_Integer` / `reduceIsBuiltinMethod`（simp の手続き。証明の項は `decide`） | 段階40 の補題。組み込みのクラス（Integer・Float・String）の値への呼び出しが、呼び出し先が等しいなら等しいこと（`DenoteCorrect` の帰納法の場合）、組み込みでない名前の呼び出しが開いたクラスに足したメソッド `Integer#f` を呼ぶこと、組み込みのクラスへの `is_a?` がヒープ（継承の印）によらないこと |
| **`Specs.IntGcdOpen.gcd_send` / `gcd_send_type_error` / `lcm_send` / `gcd_table` / `gcd_loop` / `program_output`** | Spinel の `builtins/integer.rb` の `Integer#gcd`・`lcm`・`gcdlcm` を `class Integer ... end` の形のまま書いたプログラム（段階40、int_gcd_open.rb）。整数 x, y について `x.gcd(y)` は `Int.gcd x y`、`x.lcm(y)` は `Int.lcm x y` を返し（前提は段階39 と同じ）、`is_a?(Integer)` が偽の y では TypeError「not an integer」で止まる。メソッド表は `Integer#gcd`・`Integer#lcm` が足したメソッドであることだけを前提にする。全体の出力（両モード。`decide +kernel`） |
| **`Specs.OpenClass.program_output` / `Specs.Inherit.program_output` / `Specs.InheritExc.program_output`** | 組み込みのクラスを開く形（open_class.rb）、継承・`super`・`is_a?`（inherit.rb）、自前の例外クラスの `raise`・`rescue` とヒープに置くクラスの継承（inherit_exc.rb）を使うプログラム全体の出力（両モード。`decide +kernel`） |
| `conv_of_retryO` / `retryO_congr` / `retryO_eventually` / `conv_of_rescueExO` / `rescueExO_congr` / `rescueExO_eventually` / `eval_rescueEx` / `eval_retry` / `denote_rescueEx` / `denote_retry` / `rescueLoop_succ_denote` / `eval_of_rescueLoop` | 段階41 の補題。`rescue` の `else`・`retry`（`Expr.rescueEx`）で、評価器と翻訳の `rescueLoop` が一致すること（`DenoteCorrect` の帰納法の場合。`retry` の繰り返しの上限は評価器の fuel と対応する） |
| `rescueLoop_ok` / `rescueLoop_caught` / `rescueLoop_retry` / `rescueLoop_uncaught` / `retryM_run` / `rescueExM_run` | 段階41 の仕様の証明の補題（RetryLemmas.lean）。本体が正常に終われば `else` の節、節が捕まえて `retry` で終われば上限を1つ減らして本体から、それ以外は節の結果 |
| **`Specs.RetryAttempts.flaky_call` / `select_arg` / `attempts_loop` / `attempts_call` / `program_output`** | 上限つきのやり直し（段階41、retry_attempts.rb）。1 ≤ limit、Spinel モードで limit が int64 に収まり、limit < fuel のとき、`attempts(n, limit)` は n ≤ limit なら max(n, 1)、そうでなければ -1 を返す（状態は変えない）。全体の出力（両モード。`decide +kernel`） |
| `binop_run`（前提「左辺がヒープの値でない」を足した） / `binop_int` / `binop_str` / `binop_float` / `binop_bool` / `binop_nil` / `binop_obj` / `binop_range` / `binop_sym` / `binop_exc` / `binop_ref_nonref` / `binop_ref_nil` / `binop_r_nil` / `binop_r_int` / `binop_r_str` / `binop_r_bool` / `BlockRun.allM_noOut` / `BlockRun.eqH_noOut` / `BlockRun.Good.binopO` | 段階41 の補題。二項演算は `binopO`（両辺がヒープの値のときの `==`・`!=` は Struct のメンバーを比べる `eqH`）を通り、それ以外は `evalBinOp` と同じであること |
| **`struct_reader_call` / `struct_writer_call` / `Specs.StructVec.reader_x` / `reader_y` / `writer_x` / `writer_y` / `dot_call` / `scale_call` / `program_output`** | Struct（段階41、struct_vec.rb）。メンバーの読み出し・書き込みはフィールド `@x` の読み書き。`Struct.new` のブロックに書いた `dot` は内積 x1 * x2 + y1 * y2 を返し（Spinel モードでは途中の積と和が int64 に収まる）、`scale!(m)` は自分自身を返してメンバーを (x * m, y * m) に書き換える。全体の出力（両モード。`decide +kernel`） |
| **`withIncl_nil` / `heap_set_of_fieldsGet` / `ivar_chain_hasProcRet` / `recordCtorBody_hasProcRet` / `ivar_chain_run` / `record_new_call`** | 段階42 の補題（DataLemmas.lean）。Data・Struct の `C.new(vs)` は、ヒープの末尾にフィールド（メンバー x ごとに `@x` に引数の値）のオブジェクトを置いてその参照を返し、出力・ローカル変数・ほかの番地は変えない |
| **`spaceship_int` / `clamp_call` / `between_call`** | 段階43 の補題（ComparableLemmas.lean）。Integer どうしの組み込みの `<=>` は -1・0・1（`cmpI`）。`include Comparable` を書いたクラス C で、`C#<=>` が整数を返し状態を変えないなら、Comparable#clamp は `lo <=> hi` が正なら ArgumentError、そうでなければ `v <=> lo`・`v <=> hi` の符号で v・lo・hi のどれかを返し、between? は `v <=> lo` が負でも `v <=> hi` が正でもないときだけ true（状態は変えない） |
| **`Specs.MoneyClamp.cents_call` / `reader_cents` / `cmp_call` / `clamp_call` / `between_call` / `program_output`** | モジュールの関数と include Comparable（段階43、money_clamp.rb）。`Units.cents(yen)` は `Units::CENTS` が 100 のとき yen * 100（Spinel モードでは int64 に収まる）。Money の `<=>` は金額 `@cents` を Integer の `<=>` で比べ、`clamp` は lo の金額が hi より大きければ ArgumentError、そうでなければ金額で lo 未満なら lo、hi 超なら hi、ほかは m そのもの。`between?` は lo ≤ 金額 ≤ hi のときだけ true。全体の出力（両モード。`decide +kernel`） |
| **`EachYields` / `yieldArgs_one` / `enum_sum_call` / `enum_count_call` / `foldl_optMaxStep_some` / `foldl_optMaxStep_none` / `enum_max_call`** | 段階44 の補題（EnumerableLemmas.lean）。`include Enumerable` を書いたクラス C で、`C#each` が要素 xs を順に1回ずつブロックに渡す（高階の仕様 `EachYields`）なら、Enumerable#sum は xs の和（Spinel モードでは途中の和が int64 に収まる）、count は要素の数、max は `xs.max?`（空なら nil）を返し、状態を変えない |
| **`Specs.ScoreCard.each_yields` / `each_yields_int` / `sum_call` / `count_call` / `max_call` / `program_output`** | include Enumerable（段階44、score_card.rb）。`each` は3つの点 `@first`・`@second`・`@third` を順にブロックに渡し、`sum` は3つの点の和（Spinel モードでは途中の和が int64 に収まる）、`count` は 3、`max` は最大値。全体の出力（両モード。`decide +kernel`） |
| **`EachStops` / `eachYields_of_eachStops` / `find?_of_take_none` / `find?_take_succ_none` / `enum_find_call`** | 段階45 の補題（EnumMoreLemmas.lean）。途中で止まりうる `each` の高階の仕様 `EachStops`（ブロックが `return` でない失敗で終わったら、`each` も同じ失敗で終わる）から `EachYields` が出ること、`find` は状態を変えないブロックの値が真になった最初の要素（なければ nil）を返し、状態を変えないこと（見つけたところで `break` して `each` を止める） |
| **`Specs.ScoreCard.each_stops` / `find_call`** | 段階45（score_card.rb）。`each` は3つの点を順に渡し、ブロックの失敗をそのまま伝える。`card.find { ... }` はブロックの値が真になった最初の点（なければ nil） |
| **`Specs.WordStats.program_output`** | 残りの Enumerable・`each_with_object`・`step`（段階45、word_stats.rb）。全体の出力（両モード。`decide +kernel`） |
| **`enum_any_call` / `enum_first_call` / `enum_include_call`** | 段階46 の補題（BuiltinEnumLemmas.lean）。`EachStops` から、`any?`（ブロックつき）はブロックの値が真になる要素があるか、`first`（引数なし）は最初の要素（空なら nil）、`include?(obj)` は `x == obj` が真になる要素があるかを返し、状態を変えない。答えが決まったところで `each` を止める |
| **`Specs.ScoreCard.any_call` / `first_call` / `include_call`** | 段階46（score_card.rb）。上の3つの補題を、3つの点を渡す `each` に当てはめたもの |
| **`Specs.VoteTally.program_output`** | 組み込みの Array・Hash の Enumerable（段階46、vote_tally.rb）。全体の出力（両モード。`decide +kernel`） |
| **`fstepNext_not_past_end` / `fstepNext_not_below_end`** | 段階47 の補題（FloatStepLemmas.lean）。Float の `step` がブロックに渡す値は、幅が有限で 0 でなく 0 以上なら終わりを越えず、負なら終わりを下回らない（IEEE の比較で） |
| **`floatStepSize_tenths`** | 段階47。`0.0.step(0.3, 0.1)` の回数は 4 で、素朴な `floor((0.3 - 0.0) / 0.1) + 1` の 3 と違う（CRuby の誤差 `err` の扱い。`decide +kernel`） |
| **`Specs.ScorePairs.program_output`** | `zip`・`minmax`・`minmax_by`・ブロックの引数の入れ子の分解・Float の `step`（段階47、score_pairs.rb）。全体の出力（両モード。`decide +kernel`） |
| **`blockO_splat` / `blockO_splat_eq`** | 段階48 の補題（BlockSplatLemmas.lean）。引数が2つ以上の組み込みのブロックに配列を1つ渡すと、要素を引数に束ねて本体を実行する（足りない引数は nil、多い要素は捨てる）。配列の長さが引数の数と同じなら、要素を1つずつ渡したのと同じ |
| **`strsMin_spec` / `strsMax_spec` / `strSort_perm` / `strSort_sorted`**（と `arr_min_strs_run`・`arr_max_strs_run`・`arr_sort_strs_run`） | 段階48。要素がどれも String の配列の `min` は要素のどれかで、それより辞書順で前の要素はない（`max` は後の要素がない）。`sort` は並べ替えで辞書順。辞書順（`charsCmp`）の反対称・推移律（`charsCmp_swap`・`charsCmp_trans`）を含む |
| **`Specs.RunRanges.program_output`** | 配列を分解して受け取るブロック・`chunk_while`・String の配列の `minmax`・`sort`（段階48、run_ranges.rb）。全体の出力（両モード。`decide +kernel`） |
| **`printM_run` / `printM_stdout` / `puts_stdout` / `St.stdout_cons` / `St.stdout_append`** | 段階49 の補題（FormatLemmas.lean）。オブジェクトでない値の `print` は `to_s` を改行なしでつなげて書き、nil を返す。`puts` は1つ1行（改行つき）で書く。書いたものは stdout の後ろに足される |
| **`formatE_one` / `fmtOne_int` / `fmtOne_str` / `fmtInt_nonneg` / `fmtInt_d_plain` / `padField_length` / `fmtStr_length` / `fixedDigits_frac_length`** | 段階49（FormatLemmas.lean）。指示子1つの書式に値を1つ渡す形、0 以上の整数の指示子の結果、フラグ・幅・精度のない `%d` が `Integer#to_s` と同じこと、幅を指定した欄の長さが幅と中身の長さの大きい方であること、`%.pf` の小数点以下がちょうど `p` 桁であること |
| **`BlockRun.formatE_noOut`**（と `fmtOne_noOut`・`fmtPieces_noOut`） | 段階49（BlockRunLemmas.lean）。書式の失敗は `break`・`return` の印をつけた失敗にならない（実証「Integer#times の裏づけ」の `evalBinOp_noOut` が、`String#%` を足しても成り立つ） |
| **`Specs.FormatPrint.hex_call` / `hexSpec_length` / `program_output`** | `format`・`sprintf`・`printf`・`String#%`・`print`（段階49、format_print.rb）。`hex(n)`（`"%04x" % n`）は 0 以上のどんな n でも、16 進の数字を 4 桁まで 0 で埋めたものを返す。全体の出力（両モード。`decide +kernel`） |
| **`numsPick_ints_min` / `numsPick_ints_max` / `numSort_ints` / `numSort_perm` / `numsPick_mem`**（と `arr_min_nums_run`・`arr_max_nums_run`・`arr_sort_nums_run`） | 段階50 の補題（NumMixLemmas.lean）。Integer と Float の混ざった配列の `min`・`max`・`sort` は、要素がどれも Integer なら段階19 の値と同じ。`sort` は並べ替え、`min`・`max` は要素のどれか（混ざった配列での「一番小さい」性質は Float の比較の推移律が要るので、まだ示していない） |
| **`each_arr_stops` / `blockLoop_arr_stops` / `each_arr_inv_of_stops`** | 段階50（NumMixLemmas.lean）。組み込みの `Array#each` で、ブロックが不変条件を進めて戻るか、失敗で終わりうるとき、`each` は配列を返して不変条件の終わりの形になるか、ある失敗で終わる（`break v` は値 v、ほかの失敗はそのまま）。段階45 の `EachStops` の組み込みの配列の版で、段階4 の `each_arr_inv` が系として出る |
| **`arr_enum_next` / `arr_enum_next_end` / `arr_each_enumr` / `arr_enum_pack_stops`**（と `arr_enum_scan`・`arr_enum_scan_end`・`arr_enum_nextOk`） | 段階52（EnumNextLemmas.lean）。組み込みの配列の `each` の Enumerator の外部イテレータの一般の仕様: 位置 `i` が長さより小さければ `next` は `ys[i]` を返して位置を `i + 1` に進め（Enumerator の番地だけを書き換える）、長さ以上なら StopIteration。ブロックなしの `xs.each` はヒープの末尾に位置 0 の Enumerator を作る。`%each_pack` は配列の `each` と同じに要素を渡す（Enumerator のメソッドの呼び出しを2段たどる補題） |
| **`loop_stops` / `loop_while`** | 段階52（EnumNextLemmas.lean）。値を使わない位置の `loop do ... end` は、本体が回るたびに不変条件を進めるか StopIteration で止まるなら、nil を返して止まる（回る回数は文脈の上限より少ない） |
| **`Specs.EnumExtSum.ext_sum_call`** | 段階52（enum_ext_sum.rb）。`xs.each` の Enumerator を `loop` の中で `next` して足す `ext_sum` は、どんな整数の配列 `xs` でも `xs.sum` を返し、出力を変えない（前提: 途中の和が整数のモードに収まる、長さが繰り返しの上限より小さい、Spinel モードでは長さが Integer に収まる）。上の一般の仕様を組み合わせた例 |
| **`enum_next` / `enum_next_end` / `enum_peek` / `enum_peek_end` / `enum_peek_peeked` / `enum_next_peeked` / `enum_next_done` / `enum_peek_done` / `enum_rewind`**（と `enum_scan`・`enum_scan_end`） | 段階53（EnumPeekLemmas.lean）。覚えたメソッドによらない外部イテレータの一般の仕様: `%each_pack` が値の列 `ys` を順に渡し（`PackSeq`）、`%next_ok` が nil を返す（`NextOkNil`）なら、`next`・`peek` は `ys[i]` を返すか StopIteration（終わった印を立てる）。`peek` は値を覚えて位置を進めず、覚えた値があれば `peek` はそれを返して何も変えず、`next` はそれを返して位置を進める。終わった印があれば StopIteration のまま。`rewind` は位置 0・覚えた値なし・終わった印なしに戻して self を返す。どれもヒープは Enumerator の番地だけを書き換える |
| **`arr_enum_src` / `range_enum_src` / `range_each_enumr` / `range_enum_pack_stops` / `each_range_stops`**（と `arr_packSeq`・`arr_nextOkNil`・`range_packSeq`・`range_nextOkNil`・`range_enum_nextOk`・`blockLoop_range_stops`） | 段階53（EnumPeekLemmas.lean）。配列と Range の `each` の Enumerator が上の一般の仕様の前提を満たす（Range の値の列は `lo + i`）。ブロックなしの `(lo..hi).each` は位置 0 の Enumerator を作る。途中で止まる組み込みの `Range#each` |
| **`Specs.EnumRangePeek.twice_sum_call`** | 段階53（enum_range_peek.rb）。Range の Enumerator を `peek` と `next` で回し、`rewind` してから `next` でもう一度回す `twice_sum` は、どんな Range `lo..hi` でも要素の和の2倍を返し、出力を変えない（前提: 途中の和が整数のモードに収まる、要素の数が繰り返しの上限より小さい、Spinel モードでは要素の数が Integer に収まる） |
| **`seq_enum_pack_stops` / `times_packSeq` / `upto_packSeq` / `downto_packSeq` / `char_packSeq` / `plain_nextOkNil` / `times_enumr` / `upto_enumr` / `downto_enumr` / `each_char_enumr` / `times_enum_src` / `upto_enum_src` / `downto_enum_src` / `each_char_enum_src`**（と `blockLoop_seq_stops`・`pickM_denoteList_append`・`*Next_eq`） | 段階54（EnumPrimLemmas.lean）。Integer の `times`・`upto`・`downto` と String の `each_char` の Enumerator が、段階53 の `next`・`peek`・`rewind` の一般の仕様の前提を満たす（値の列は `0..n-1`・`n..m`・`n, n-1, ..., m`・1文字ずつの String）。ブロックなしの呼び出しは位置 0 の Enumerator を作る |
| **`arr_find_call` / `arr_any_call`**（と `filter_ne_of_lookup_none`・`restore_set_of_none`） | 段階54（ArrFindLemmas.lean）。組み込みの Array の `find`・`any?`（ブロックつき）の一般の仕様: ブロックが状態を変えずに要素 `x` について `q x` を返すなら、`find` は `q x` が真になる最初の要素（なければ nil）、`any?` はそういう要素があるかを返し、状態を変えない |
| **`Specs.EnumPrimNext.char_count_call` / `down_sum_call`** | 段階54（enum_prim_next.rb）。`s.each_char` の Enumerator を `next` で最後まで回して数える `char_count` は文字の数を、`hi.downto(lo)` の Enumerator を `next` で回して足す `down_sum` は `hi, hi-1, ..., lo` の和を返し、出力を変えない（前提: 回数が繰り返しの上限より小さい、Spinel モードでは Integer に収まる、`down_sum` は途中の和が整数のモードに収まる） |
| **`Specs.ArrFindAny.first_over_call` / `any_over_call`** | 段階54（arr_find_any.rb）。`xs.find { |x| x > t }`・`xs.any? { |x| x > t }` は、どんな Integer の配列でも、`t` より大きい最初の要素（なければ nil）・そういう要素があるか、を返し、状態を変えない（前提: 要素の数が繰り返しの上限より小さい） |
| **`enum_next_r` / `enum_next_end_r` / `enum_peek_r` / `enum_peek_end_r`**（と `enum_scan_r`・`enum_scan_end_r`・`nextOkNilD_of`・`nextOkNilD_mono`） | 段階55（WithIndexLemmas.lean）。ヒープが伸びてよい形の外部イテレータの一般の仕様: `%each_pack` が `i` 番目にそのときのヒープで `R i` を満たす値を渡し、ブロックと `%each_pack` がヒープの末尾に足すだけで、ブロックの `break` が `%each_pack` の外へ抜けるなら（`PackSeqR`）、`next`・`peek` は回し直したあとのヒープ `st.heap ++ t` で `R i` を満たす値を返すか StopIteration。ヒープは末尾に足したうえで Enumerator の番地だけを書き換える。段階53 の `PackSeq` より強い前提で、段階53 の定理は変えずに残した |
| **`arr_packSeqR` / `range_packSeqR` / `seq_enum_pack_r` / `times_packSeqR` / `upto_packSeqR` / `downto_packSeqR` / `char_packSeqR`**（と `*_enum_srcR`・`seqR_mono`） | 段階55（WithIndexLemmas.lean）。配列・Range・Integer・String の Enumerator が `PackSeqR`（値は `ys[i]`）を満たす（段階52〜54 の `%each_pack` の補題を、ブロックがヒープを伸ばしてよい形で示し直したもの） |
| **`wi_packSeqR` / `wi_nextOkNil` / `wi_enum_src` / `with_index_enumr`** | 段階55（WithIndexLemmas.lean）。`e.with_index(off)` の Enumerator は、元の Enumerator が `PackSeqR`（深さ `d`）と `NextOkNilD` を満たせば、深さ `d + 2` で両方を満たす（`i` 番目の値はヒープの新しい番地の配列 `[x, off + i]`）。ブロックなしの `e.with_index(off)` は位置 0 の Enumerator を作る |
| **`Specs.EnumWithIndex.weighted_sum_call`** | 段階55（enum_with_index.rb）。`xs.each.with_index(1)` の Enumerator を `next` で最後まで回して `pair[0] * pair[1]` を足す `weighted_sum` は、どんな Integer の配列でも `xs[0]*1 + xs[1]*2 + ...` を返し、出力を変えない（前提: 要素の数が繰り返しの上限より小さい、Spinel モードでは添字が Integer に収まる、途中の積と和が整数のモードに収まる） |
| **`loop_value` / `arr_enum_pack_stops_v`**（と `evalSend_stop_iteration`・`dispatchO_exc_result`・`stopIter_catches_var`・`lookup_filter*`） | 段階56（EnumNextLemmas.lean）。値を使う位置の `loop do ... end` は、本体が回るたびに不変条件を進めるか StopIteration で止まるなら、その StopIteration の result `r` を返し、止まったときの性質 `Q r` が成り立つ。配列の `%each_pack` は止まらずに回し終えると配列そのものを返す |
| **`Specs.LoopResult.drain_call`** | 段階56（loop_result.rb）。`e = xs.each; loop { e.next }` の値は、どんな配列でも `xs` そのもの（同じ番地の参照）で、出力と配列の中身を変えない（前提: 長さが繰り返しの上限より小さい、Spinel モードでは長さが Integer に収まる） |
| **`range_find_call` / `range_any_call` / `hash_find_call` / `hash_any_call` / `each_assoc_stops`**（と `each_range_stops'`・`blockLoop_assoc_stops`・`hashIterSet_back_append`・`arrGet_hashIterSet`・`HashFound`） | 段階57（RangeHashFindLemmas.lean）。組み込みの Range・Hash の `find`・`any?`（ブロックつき）の一般の仕様。Range は `arr_find_call` と同じ形で状態を変えない。Hash は Enumerable の本体の `%each_assoc` が組ごとに配列 `[k, v]` をヒープの末尾に作るので、ブロックが組の配列について `q k v` を返すなら、`find` は `q k v` が真になる最初の組の配列（番地の中身が `[k, v]`）か nil、`any?` はそういう組があるかを返し、状態はヒープの末尾が伸びるだけ |
| **`Specs.RangeHashFind.first_over_r_call` / `any_over_r_call` / `first_val_over_call` / `any_val_over_call`** | 段階57（range_hash_find.rb）。`(lo..hi).find { |x| x > t }` は `max lo (t + 1)`（それが `hi` 以下のとき。でなければ nil）、`(lo..hi).any? { |x| x > t }` は `lo ≤ hi ∧ t < hi`。キーも値も Integer の Hash で `h.find { |k, v| v > t }` は値が `t` より大きい最初の組の配列（なければ nil）、`h.any? { |k, v| v > t }` はそういう組があるか（前提: 範囲の長さ・組の数が繰り返しの上限より小さい） |
| **`enum_all_call` / `enum_none_call` / `arr_all_call` / `arr_none_call` / `arr_find_index_call` / `range_all_call` / `range_none_call` / `range_find_index_call` / `hash_all_call` / `hash_none_call` / `hash_find_index_call`** | 段階58（PredIndexLemmas.lean）。`all?`・`none?`・`find_index`（ブロックつき）の一般の仕様。ブロックが状態を変えずに要素 `x`（Hash は組の配列 `[k, v]`）について `q x` を返すなら、`all?` は全部で真か、`none?` は真になるものがないか、`find_index` は真になる最初の添字（なければ nil）を返す。include したクラスは `EachStops`、Array・Range は状態を変えず、Hash はヒープの末尾が伸びるだけ。`find_index` は添字を足すので、Spinel のモードでは要素の数が `2^63 - 1` より小さいことを前提にする |
| **`arr_ewi_packSeqR` / `range_ewi_packSeqR` / `arr_ewi_nextOkNil` / `arr_ewi_enum_src` / `range_ewi_enum_src` / `arr_each_with_index_enumr` / `range_each_with_index_enumr`**（と `blockLoop_idx_stops`・`ewiR_mono`・`ewiBlk_*`） | 段階59（EwiEnumLemmas.lean）。ブロックなしの `xs.each_with_index`（配列・Range）は位置 0 の Enumerator を作り、その Enumerator は段階55 の `PackSeqR`（深さ 0。`i` 番目の値はヒープの新しい番地の配列 `[ys[i], i]`）と `NextOkNilD` を満たす。`next`・`peek` の一般の仕様がそのまま使える |
| **`arr_find_index_val_call` / `arr_find_index_int_call`** | 段階59（FindIndexValLemmas.lean）。組み込みの Array の `find_index(obj)`（値を渡す形）: `x == obj` が状態を変えずに `q x` を返すなら、`q x` が真になる最初の添字（なければ nil）を返し、状態を変えない。Integer の配列と Integer の値なら `xs.findIdx? (· = n)`。Spinel のモードでは要素の数が `2^63 - 1` より小さいことを前提にする |
| **`arr_chunk_p_yields` / `chunkYields_fwd` / `arr_chunk_y_yields` / `enumr_chunk_each_yields` / `arr_chunk_enumr`**（と `chunkRuns_length_le`・`chunkAcc_take_*`・`plainKey_*`・`restoreVars_lookup_*`） | 段階60（ChunkPLemmas.lean・ChunkEachLemmas.lean。区切りのモデルは ChunkModel.lean、前提の形 `ChunkYields` は YieldProtocol.lean）。ブロックを覚えた `chunk` の Enumerator（`x.%chunk_e(pr)` が組の配列 `[x, pr]` と Enumerator を作る）の `each` は、Proc が状態を変えずに Integer・true / false・String のキーを返すなら、`chunk` の区切り（`chunkRuns`）を順に、ヒープの新しい配列 `[キー, 要素の配列]` にしてブロックに渡す（`ChunkYields`。ブロックはヒープの末尾に足してよく、不変条件を区切りの数だけ進める） |
| **`Specs.ChunkEach.count_runs_call`** | 段階60（chunk_each.rb）。どんな Integer の配列でも、`xs.chunk { |x| x.even? }.each { |_k, _v| n += 1 }` で数えた数は偶奇をキーにした区切り `evenRuns xs` の長さで、出力は変えない（前提: 要素の数が繰り返しの上限より小さく、Spinel のモードでは `2^63 - 1` より小さい） |
| **`arr_slice_p_yields` / `arr_slice_y_yields` / `enumr_slice_each_yields` / `arr_slice_enumr`**（と `sliceRuns_flatten`・`sliceRuns_sum_length`・`sliceRuns_ne_nil`・`sliceRuns_length_le`・`sliceAcc_take_*`） | 段階61（SliceEachLemmas.lean。区切りのモデルは SliceModel.lean）。ブロックを覚えた `chunk_while`・`slice_when` の Enumerator（`x.%chunk_while_e(pr)`・`x.%slice_when_e(pr)`）の `each` は、Proc が状態を変えずに `x` の要素どうしで true / false を返すなら、となりどうしで切った区切り（`sliceRuns`。`chunk_while` は Proc の値の否定で切る `sliceCut`）の配列を順にブロックに渡す（段階60 の `ChunkYields` の形）。区切りはつなぐと元の列に戻り、どれも空でない |
| **`Specs.SliceEach.count_equal_runs_call` / `Specs.SliceEach.total_slice_size_call`** | 段階61（slice_each.rb）。どんな Integer の配列でも、`xs.chunk_while { |a, b| a == b }.each { |_r| n += 1 }` で数えた数はとなりが等しいあいだ続く区切り `equalRuns xs` の長さ、`xs.slice_when { |a, b| b < a }.each { |r| t += r.size }` で足した長さの和は `xs.length` で、どちらも出力は変えない（前提: 要素の数が繰り返しの上限より小さく、Spinel のモードでは `2^63 - 1` より小さい） |
| **`sliceRuns_adj` / `sliceRuns_infix` / `sliceRuns_covers` / `maxLen_mem` / `le_maxLen`**（と `AdjAll`・`adjAll_*`・`infix_concat_split`・`suffix_concat_split`） | 段階62（SliceRunLemmas.lean）。`sliceRuns cut xs` のどの区切りも、元の列の連続した部分で、中のとなりどうしで `cut` が偽。元の列の連続した空でない部分で、となりどうしで `cut` が偽のものは、どれかの区切りより長くない（区切りは極大）。`maxLen` は区切りの長さの最大で、どの区切りもそれより長くなく、空でなければどれかの区切りの長さに等しい。どれも List の上の証明 |
| **`Specs.SliceEach.longest_ascending_call` / `Specs.SliceEach.longest_ascending_spec` / `Specs.SliceEach.equalRuns_contents`** | 段階62（slice_each.rb）。どんな Integer の配列 `xs` でも、`xs.slice_when { |a, b| b <= a }.each { |r| best = r.size if r.size > best }` が返す値は増えていく区切りの長さの最大で、それは「`xs` の連続した部分で狭義に増えていくものの長さの最大」（どの狭義に増えていく連続した部分もそれより長くなく、その長さの部分がある）。出力は変えない（前提: 要素の数が繰り返しの上限より小さいことだけ。足し算をしないので Spinel のモードの数の範囲の前提はいらない）。`equalRuns xs` のどの区切りも `xs` の連続した部分で、中のとなりどうしが等しい |
| **`arr_chunk_p_yieldsW` / `chunkYieldsW_fwd` / `arr_chunk_y_yieldsW` / `enumr_chunk_pack_yieldsW`**（と `HeapUpd`・`HeapUpd.*`・`heapUpd_false_iff`・`chunkYields_of_W`） | 段階63（YieldProtocol.lean・ChunkPLemmas.lean・ChunkEachLemmas.lean）。段階60 の `ChunkYields` を、ブロックがヒープの決まった番地（`W`）を書き換えてよい形 `ChunkYieldsW` に広げたもの。`W` が空なら `ChunkYields` に戻る（段階60 の `arr_chunk_p_yields` はこの系にした。主張は変えていない）。chunk の Enumerator の `%each_pack`（Enumerable の本体が呼ぶ `each`）も区切りを順に渡す |
| **`enumr_map_yieldsW` / `enumr_chunk_map`**（と `builtinEnumTarget_enumrMap`・`heapUpd_alloc_mono`） | 段階63（ChunkMapLemmas.lean）。Enumerator の `map { ... }` は、`%each_pack` が値を順に渡すなら、新しい配列を作り、ブロックの値を順に集めて返す（ブロックはヒープの末尾に足すだけ。結果の配列の外の番地は変えない）。`enumr_chunk_map` は chunk の Enumerator の場合 |
| **`chunkRuns_flatten` / `chunkRuns_sum_length` / `chunkRuns_ne_nil` / `chunkRuns_keys_adj` / `chunkRuns_key_mem`** | 段階63（ChunkRunLemmas.lean）。`chunk` の区切りはつなぐと元の要素の列で、どれも空でなく、となりの区切りのキーは違い、キーはどれかの要素のキー。どれも List の上の証明 |
| **`Specs.ChunkMap.run_sizes_call` / `run_sizes_spec` / `run_keys_call` / `run_keys_spec` / `run_pairs_call`**（と `even_chunk_map`・`even_chunk_map_alloc`） | 段階63（chunk_map.rb）。どんな Integer の配列でも、`xs.chunk { |x| x.even? }.map { |_k, v| v.size }` は正の Integer の列で和が `xs.length` の新しい配列、`.map { |k, _v| k }` はとなりどうしが違う true / false の列の新しい配列、`.map { |k, v| [k, v.size] }` は区切りごとの新しい配列 `[キー, 長さ]` の配列を返す。出力と、呼び出す前からあるヒープのオブジェクトは変えない（前提: 要素の数が繰り返しの上限より小さいことだけ。足し算をしないので Spinel のモードの数の範囲の前提はいらない） |
| **`arr_chunk_p_yieldsF` / `arr_chunk_y_yieldsF` / `enumr_chunk_pack_yieldsF`**（と `runRF`・`runRF_runR`・`ChunkYieldsW.mono_R`） | 段階64（ChunkPLemmas.lean・ChunkEachLemmas.lean）。段階63 の3つの補題の、渡す配列 `[キー, 区切りの配列]` と区切りの配列が呼び出しの中で新しく作った番地にあること（`runRF`）まで述べる形。段階63 の `arr_chunk_p_yieldsW`・`arr_chunk_y_yieldsW`・`enumr_chunk_pack_yieldsW` は主張を変えずにこの系にした |
| **`enumr_to_a_yieldsW` / `enumr_select_yieldsW` / `enumr_reject_yieldsW`**（と `builtinEnumTarget_enumrToA` など） | 段階64（EnumrSelectLemmas.lean）。Enumerator の `to_a`・`entries`・`select`・`filter`・`find_all`・`reject` は、`%each_pack` が値を順に渡すなら（`ChunkYieldsW`）、渡された値（`select` はブロックの値が truthy のもの、`reject` は truthy でないもの）を順に集めた新しい配列を返す。結果の配列の外の番地は変えない。`chunk` によらない形 |
| **`enumr_chunk_to_a` / `enumr_chunk_select` / `enumr_chunk_reject`**（と `enumr_chunk_packF`・`RunsAtF`・`chunkRuns_mem_pair`） | 段階64（EnumrSelectLemmas.lean。`enumr_chunk_packF` は ChunkEachLemmas.lean、`chunkRuns_mem_pair` は ChunkRunLemmas.lean）。chunk の Enumerator の場合: 区切り `[キー, 要素の配列]` を（`select` はブロックの値で選んで）順に並べた新しい配列を返す。`chunkRuns_mem_pair` は区切りの要素がその区切りのキーと組で元の列にあること（List の上の証明） |
| **`Specs.ChunkSelect.long_runs_call` / `long_runs_spec` / `odd_runs_call` / `odd_runs_spec` / `runs_of_call` / `runs_of_spec`**（と `even_chunk_select`・`even_chunk_reject`・`evenRuns_parity`） | 段階64（chunk_select.rb）。どんな Integer の配列でも、`xs.chunk { |x| x.even? }.select { |_k, v| v.size >= 2 }` は偶奇で切った区切りのうち長さ2以上のもの、`.reject { |k, _v| k }` は奇数の区切り（中の要素はどれも奇数）、Enumerator を変数に入れてからの `to_a` は区切りの全部（空の区切りはなく、キーは中の要素の偶奇、となりのキーは違い、つなぐと `xs`）を、`[キー, 要素の配列]` の新しい配列の列で返す。出力と、呼び出す前からあるヒープのオブジェクトは変えない（前提: 要素の数が繰り返しの上限より小さいことだけ） |
| **`arr_slice_p_yieldsF` / `arr_slice_y_yieldsF` / `enumr_slice_pack_yieldsF` / `enumr_slice_packF`**（と `sliceRF`・`sliceRF_sliceR`） | 段階65（SliceEachLemmas.lean）。段階61 の `chunk_while`・`slice_when` の中心の繰り返しを、ブロックがヒープの決まった番地（`W`）を書き換えてよい形 `ChunkYieldsW` で、渡す区切りの配列が呼び出しの中で新しく作った番地にあること（`sliceRF`）まで述べる形にしたもの。段階61 の `arr_slice_p_yields` は主張を変えずにこの系にした。Enumerator の `%each_pack`（Enumerable の本体が呼ぶ `each`）も区切りを順に渡す |
| **`enumr_slice_map` / `enumr_slice_to_a` / `enumr_slice_select` / `enumr_slice_reject`**（と `SliceAtF`・`SliceAtF.*`） | 段階65（SliceMapLemmas.lean）。`chunk_while`・`slice_when` の Enumerator の `map`・`to_a`・`select`・`reject` は、区切りの配列を順に渡し、ブロックの値（`to_a`・`select`・`reject` は区切りの配列そのもの）を集めた新しい配列を返す。段階63・64 の一般の仕様に `enumr_slice_packF` を渡したもの |
| **`enumr_filter_map_yieldsW` / `enumr_chunk_filter_map` / `enumr_slice_filter_map`**（と `builtinEnumTarget_enumrFilterMap`） | 段階65（SliceMapLemmas.lean）。Enumerator の `filter_map { ... }` は、`%each_pack` が値を順に渡すなら（`ChunkYieldsW`）、ブロックの値のうち truthy なものを順に集めた新しい配列を返す（`chunk` によらない形）。`chunk`・`chunk_while`・`slice_when` の場合 |
| **`Specs.SliceMap.run_lengths_call` / `run_lengths_spec` / `long_ascents_call` / `long_ascents_spec` / `repeated_runs_call` / `repeated_runs_spec` / `repeat_counts_call` / `repeat_counts_spec` / `ascents_of_call` / `ascents_of_spec`**（と `sm_slice_map` などの骨組み・`equalRuns_seg`・`ascRuns_seg`） | 段階65（slice_map.rb）。どんな Integer の配列でも、`xs.chunk_while { |a, b| a == b }.map { |r| r.size }` は正の Integer の列（`xs` をその長さで順に分けるとどの部分も同じ値だけが並び、和は要素の数。ランレングス）、`xs.slice_when { |a, b| b <= a }.select { |r| r.size >= 2 }` は狭義に増える長さ2以上の連続した部分、`chunk_while { |a, b| a == b }.reject { |r| r.size < 2 }` は同じ値が2つ以上並ぶ連続した部分、`.filter_map { |r| r.size if r.size >= 2 }` はその長さ、Enumerator を変数に入れてからの `to_a` は狭義に増える連続した部分の全部（つなぐと `xs`）を返す。出力と、呼び出す前からあるヒープのオブジェクトは変えない（前提: 要素の数が繰り返しの上限より小さいことだけ） |
| **`enumr_partition_yieldsW` / `enumr_chunk_partition` / `enumr_slice_partition` / `enumr_slice_partition_sel`**（と `PartW`・`enumr_chunk_packP`・`enumr_slice_packP`・`builtinEnumTarget_enumrPartition`） | 段階66（PartitionLemmas.lean。`PartW` は YieldProtocol.lean、`enumr_chunk_packP`・`enumr_slice_packP` は ChunkEachLemmas.lean・SliceEachLemmas.lean）。Enumerator の `partition { ... }` は、`%each_pack` が2つの結果の配列を書き換えてよい形で値を順に渡すなら（`ChunkYieldsW (PartW h)`）、ブロックの値が truthy な値の配列と、そうでない値の配列の組を新しい配列で返す（`chunk` によらない形）。`chunk`・`chunk_while`・`slice_when` の場合 |
| **`PackStopsW` / `chunkYieldsW_of_packStopsW` / `enumr_take_while_stopsW` / `arr_packStopsW` / `range_packStopsW` / `enumr_arr_take_while` / `enumr_range_take_while`**（と `builtinEnumTarget_enumrTakeWhile`） | 段階66（PartitionLemmas.lean。`PackStopsW`・`chunkYieldsW_of_packStopsW` は YieldProtocol.lean）。`%each_pack` が、書き換えてよい番地つきで途中で `break` で止まりうる形で値を順に渡すなら（`PackStopsW`）、Enumerator の `take_while { ... }` はブロックの値が truthy なあいだ値を集め、truthy でない値で止めた新しい配列を返す。配列・Range の `each` の Enumerator は `PackStopsW` を満たす |
| **`Specs.EnumrPartition.split_ascents_call` / `split_ascents_spec` / `positive_prefix_call` / `before_multiple_of_3_call`**（と `tw_step`・`takeWhile_eq_take` など） | 段階66（enumr_partition.rb）。どんな Integer の配列でも、`xs.slice_when { |a, b| b <= a }.partition { |r| r.size >= 2 }` は、狭義に増える長さ2以上の連続した部分の列と、1つの要素だけの配列の列の組（数の和は増えていく区切りの数）、`xs.each.take_while { |x| x > 0 }` は `xs.takeWhile (0 < ·)`、`(lo..hi).each.take_while { |x| x % 3 != 0 }` は `lo..hi` の先頭から続く 3 の倍数でない数を、新しい配列で返す。出力と、呼び出す前からあるヒープのオブジェクトは変えない（前提: 要素の数が繰り返しの上限より小さいことだけ） |
| **`arr_while_call` / `arr_take_while_call` / `arr_drop_while_call`**（と `builtinEnumTarget_aryTakeWhile`・`builtinEnumTarget_aryDropWhile`・`takeWhile_length_of_take` など） | 段階68（DropWhileLemmas.lean）。組み込みの Array の `take_while`・`drop_while` は、ブロックが状態を変えずに `q x` を返すなら、`xs.takeWhile p`・`xs.dropWhile p`（`p x = (q x).truthy`）の新しい配列を返す（前提: 要素の数が繰り返しの上限より小さいこと、Spinel のモードでは `2^63 - 1` より小さいこと） |
| **`enumr_drop_while_yieldsW` / `enumr_drop_while_sel` / `enumr_arr_drop_while` / `enumr_range_drop_while` / `enumr_chunk_drop_while` / `enumr_slice_drop_while_v`**（と `builtinEnumTarget_enumrDropWhile`・`dropWhile_snoc_of_all` など） | 段階68（DropWhileLemmas.lean）。`%each_pack` が結果の配列を書き換えてよい形で値を順に渡すなら（`ChunkYieldsW`）、Enumerator の `drop_while { ... }` は、ブロックの値が truthy でない値が来るまで捨て、そこから後ろを全部集めた新しい配列を返す。配列・Range の `each`、`chunk`・`chunk_while`・`slice_when` の Enumerator の場合も |
| **`Specs.DropWhile.over_prefix_call` / `after_over_call` / `from_non_positive_call` / `runs_from_short_call`** | 段階68（drop_while.rb）。どんな Integer の配列でも、`xs.take_while { |x| x > t }`・`xs.drop_while { |x| x > t }` は `ns.takeWhile (· > t)`・`ns.dropWhile (· > t)`、`xs.each.drop_while { |x| x > 0 }` は `xs.dropWhile (0 < ·)`、`xs.slice_when { |a, b| b <= a }.drop_while { |r| r.size >= 2 }` は増えていく区切りの先頭から続く長さ2以上の区切りを捨てた残りを、新しい配列で返す |
| **`chunkStopsW_fwd` / `arr_chunk_p_stopsF` / `arr_chunk_y_stopsF` / `enumr_chunk_pack_stopsF` / `arr_slice_p_stopsF_v` / `arr_slice_y_stopsF_v` / `enumr_slice_pack_stopsF_v`**（と `ChunkStopsW`・`enumr_chunk_packS`・`enumr_slice_packS_v`） | 段階69（YieldProtocol.lean・ChunkPLemmas.lean・ChunkEachLemmas.lean・SliceEachLemmas.lean）。`chunk`・`chunk_while`・`slice_when` の Enumerator の `%each_pack` は、外のブロックが `break` で抜けてよい形（段階66 の `PackStopsW`）でも区切りを順に渡す。外のブロックの `break` は、`%chunk_p` の中の `each`・受け渡しの `%chunk_y`・`%each_pack` をそのまま素通りする |
| **`enumr_take_while_sel` / `enumr_chunk_take_while` / `enumr_slice_take_while_v`**（と `takeWhile_eq_take_of`） | 段階69（ChunkTakeWhileLemmas.lean）。ブロックの値の真偽が渡す値ごとに決まる（`sel rs[i]`）なら、Enumerator の `take_while { ... }` は `rs.takeWhile sel` を表す新しい配列を返す。`chunk`・`chunk_while`・`slice_when` の Enumerator の場合も（区切りの列は `RunsAtF`・`SliceAtF`） |
| **`sliceRuns_bnd` / `sliceRuns_maximal`**（と `SliceBnd`・`sliceStep_bnd`） | 段階69（SliceRunLemmas.lean）。`slice_when`・`chunk_while` の区切りは、となりあう区切りの境目でいつも `cut` が真。どの区切りも、元の列を `l ++ r ++ m` と分けたとき両どなりで切れていて、それ以上どちらにも伸ばせない |
| **`Specs.ChunkTakeWhile.long_head_runs_call` / `long_ascent_prefix_call` / `ascRuns_maximal` / `long_ascent_prefix_spec` / `long_ascents_maximal`** | 段階69（chunk_take_while.rb）。どんな Integer の配列でも、`xs.chunk { |x| x.even? }.take_while { |_k, v| v.size >= 2 }`・`xs.slice_when { |a, b| b <= a }.take_while { |r| r.size >= 2 }` は区切りの先頭から続く長さ2以上のものを新しい配列で返す。返す増えていく区切りは（段階65 の `long_ascents` の `select` も）どれも、どちらにも伸ばせない極大な狭義に増えていく部分 |
| **`arr_chunk_p_yieldsK` / `arr_chunk_y_yieldsK` / `enumr_chunk_pack_yieldsK` / `enumr_chunk_each_yieldsK` / `enumr_chunk_to_aK` / `enumr_chunk_selectK` / `enumr_chunk_rejectK` / `enumr_chunk_mapK`**（と `chunkRunsK`・`NormKey`・`ChunkKey`・`normKey_eq`・`ordSym_index`・`arr_chunk_p_yieldsF_of_K`） | 段階70（ChunkKeyLemmas.lean。区切りのモデルとキーの種類は ChunkModel.lean、`%chunk_p`・`%chunk_y`・`%each_pack`・`each` の仕様は ChunkPLemmas.lean・ChunkEachLemmas.lean）。`chunk` のキーの Proc が `_` で始まらない Symbol や、特別な値 nil・`:_separator`（要素を捨てて区切りを閉じる）・`:_alone`（要素1つの区切り）を返しても、`chunk` の Enumerator の `each`・`to_a`・`select`・`reject`・`map` は区切り `chunkRunsK` を順に渡す。キーがすべてふつうなら `chunkRunsK = chunkRuns`（`chunkRunsK_eq_of_norm`） |
| **`chunkRunsK_flatten` / `chunkRunsK_key_not_drop` / `chunkRunsK_ne_nil` / `chunkRunsK_alone`** | 段階70（ChunkRunLemmas.lean）。区切りをつなぐとキーが nil・`:_separator` でない要素の列になり、区切りのキーは nil・`:_separator` にならず、どの区切りも空でなく、`:_alone` の区切りは要素1つ |
| **`Specs.ChunkKeys.nonzero_sizes_spec` / `parity_keys_spec` / `alone_sizes_spec`**（と `*_call`・`key_chunk_map`） | 段階70（chunk_keys.rb）。どんな Integer の配列でも、`xs.chunk { |x| x == 0 ? nil : true }.map { |_k, v| v.size }` は和が 0 でない要素の数の正の数の列、`xs.chunk { |x| x.even? ? :even : :odd }.map { |k, _v| k }` は `:even`・`:odd` がとなりどうし違う列、`xs.chunk { |x| x == 0 ? :_alone : x > 0 }.map { |_k, v| v.size }` は和が要素の数の正の数の列を新しい配列で返す |
| **`range_take_while_call` / `range_drop_while_call` / `hash_take_while_call` / `hash_drop_while_call`**（と `HashPairs`・`take_takeWhile_of_all`） | 段階71（RangeHashWhileLemmas.lean）。ブロックが状態を変えずに要素ごとの値 `q` を返すなら、組み込みの Range の `take_while`・`drop_while` は `rangeVals lo up x` の `takeWhile`・`dropWhile` の新しい配列を返す。Hash では、結果の新しい配列の中身が `es.takeWhile`・`es.dropWhile` の組を順に表す組の配列（`HashPairs`: 番地とその番地の配列 `[k, v]`）で、状態はヒープの末尾が伸びるだけ |
| **`range_find_index_val_call` / `range_find_index_int_call`** | 段階71（RangeHashWhileLemmas.lean）。値を渡す `(lo..up).find_index(obj)` は `x == obj` が真になる最初の添字（なければ nil）を返し、Integer の `n` なら `n` が範囲の中にあるとき `n - lo`。Spinel のモードでは範囲の長さが `2^63 - 1` より小さいことが前提 |
| **`Specs.RangeHashWhile.below_prefix_r_call` / `from_r_call` / `val_over_prefix_call` / `after_val_over_call` / `index_of_r_call`**（と `rangeVals_takeWhile_lt`・`rangeVals_dropWhile_lt`） | 段階71（range_hash_while.rb）。どんな Integer の `lo`・`hi`・`t` でも、`(lo..hi).take_while { |x| x < t }` は `lo..min hi (t - 1)`、`drop_while` は `max lo t..hi` の新しい配列。キーも値も Integer の Hash で `h.take_while { |k, v| v > t }`・`drop_while` は組の列 `ps` の `takeWhile`・`dropWhile` を表す組の配列。`(lo..hi).find_index(n)` は `n` が範囲の中なら `n - lo`、でなければ nil |
| **`enumr_chunk_partitionK` / `enumr_chunk_partition_selK` / `enumr_chunk_drop_whileK` / `enumr_chunk_take_whileK`**（と `enumr_chunk_packPK`・`arr_chunk_p_stopsK`・`arr_chunk_y_stopsK`・`enumr_chunk_pack_stopsK`・`enumr_chunk_packSK`） | 段階72（ChunkKeyWhileLemmas.lean。`%chunk_p`・`%chunk_y`・`%each_pack` の仕様は ChunkPLemmas.lean・ChunkEachLemmas.lean）。`chunk` のキーの Proc が Symbol・nil・`:_separator`・`:_alone`（`ChunkKey`）を返しても、`chunk` の Enumerator の `partition` は区切り `chunkRunsK` をブロックの値で2つに分けた配列の組、`drop_while` は先頭から続く truthy な区切りを捨てた残り、`take_while` は先頭から続く truthy な区切り（ブロックが falsy になったら `break` で止める）の新しい配列を返す |
| **`chunkRunsK_mem`** | 段階72（ChunkRunLemmas.lean）。区切り `chunkRunsK kxs` のどの区切りの中のどの要素 `x` も、組 `(区切りのキー, x)` が `kxs` に入っている（その要素のキーは区切りのキー） |
| **`Specs.ChunkKeyWhile.head_pos_runs_spec` / `after_pos_runs_spec` / `split_runs_spec`**（と `*_call`・`ckw_chunk_enumr`・`keyRuns_elem`） | 段階72（chunk_key_while.rb）。どんな Integer の配列でも、`xs.chunk { |x| x == 0 ? nil : (x > 0 ? :pos : :neg) }.take_while { |k, _v| k == :pos }` はキーが `:pos` で中の要素がどれも正の区切りを、`drop_while` は残り（先頭はキーが `:pos` でない）を返し、2つをつなぐと区切り全体。`xs.chunk { |x| x.even? ? :even : :odd }.partition { |_k, v| v.size >= 2 }` の組の1つ目の区切りはどれも長さ2以上、2つ目はどれも要素1つで、中の要素の偶奇はキーどおり |
| **`enumr_chunk_each_errK` / `enumr_chunk_map_errK`**（と `ChunkErrW`・`arr_chunk_p_errK`・`arr_chunk_y_errK`・`enumr_chunk_pack_errK`・`chunkErrW_fwd`・`enumr_map_errW`・`callBlockO_exc`・`reservedSym_index`・`chunkAccK_take_acc_prefix`） | 段階73（ChunkReservedLemmas.lean。`ChunkErrW`・`chunkErrW_fwd` は YieldProtocol.lean、`%chunk_p`・`%chunk_y`・`%each_pack`・`each` の仕様は ChunkPLemmas.lean・ChunkEachLemmas.lean）。`chunk` のキーの Proc が、先頭の `ks.length` 個の要素で `ChunkKey` を返し、次の要素で `_` で始まるほかの Symbol（`ReservedSym`: `:_alone`・`:_separator` でない）を返すなら、`chunk` の Enumerator の `each`・`map` は、それまでに閉じた区切り（`(chunkAccK (ks.zip ys)).2`。ためている途中の区切りは渡さない）を順にブロックに渡したあと、RuntimeError（`symbols beginning with an underscore are reserved`）で止まる。後ろの要素のキーは求めない |
| **`Specs.ChunkReserved.run_sizes_err`**（と `neg_proc_call`） | 段階73（chunk_reserved.rb）。どんな Integer の配列でも、負の数があれば `xs.chunk { |x| x < 0 ? :_neg : x.even? }.map { |_k, v| v.size }` は RuntimeError で止まり、出力は変わらない |
| **`enumr_each_with_index_yields` / `enumr_chunk_each_with_indexK`**（と `builtinEnumTarget_enumrEachWithIndex`・`chunkRunsK_length_le`・`length_le_flatten_of_ne_nil`） | 段階74（ChunkKeyIndexLemmas.lean。`chunkRunsK_length_le` は ChunkRunLemmas.lean）。覚えたメソッドが値を使うもの（`map` など）でない Enumerator の `%each_pack` が `n` 個の値を順に渡すなら（`ChunkYields`）、`each_with_index { |v, i| ... }` は `i` 番目の値と添字 `i` を順にブロックに渡す（Spinel のモードでは `n < 2^63 - 1`）。キーが `ChunkKey` の `chunk` の Enumerator では区切り `chunkRunsK` を添字つきで渡す。区切りの数は要素の数以下 |
| **`enumr_chunk_filter_mapK`** | 段階74（ChunkKeyIndexLemmas.lean）。キーが `ChunkKey` の `chunk` の Enumerator の `filter_map` は、区切り `chunkRunsK` を順にブロックに渡し、ブロックの値のうち truthy なものを集めた新しい配列を返す |
| **`enumr_to_a_errW` / `enumr_select_errW` / `enumr_filter_map_errW` / `enumr_partition_errW`** | 段階74（ChunkKeyIndexLemmas.lean）。段階73 の `enumr_map_errW` と同じく、Enumerator の `%each_pack` が `n` 個を渡したあと例外で止まるなら（`ChunkErrW`）、`to_a`・`entries`・`select`・`filter`・`find_all`・`filter_map`・`partition` も同じ例外で止まる。止まったときのヒープと出力は、それまでに渡した値で進めた不変条件を満たす |
| **`enumr_chunk_to_a_errK` / `enumr_chunk_select_errK` / `enumr_chunk_filter_map_errK` / `enumr_chunk_partition_errK`**（と `enumr_chunk_pack_errKF`） | 段階74（ChunkKeyIndexLemmas.lean。`enumr_chunk_pack_errKF` は ChunkEachLemmas.lean）。`chunk` のキーの Proc が、先頭の `ks.length` 個で `ChunkKey`、次の要素で予約された Symbol を返すなら、`chunk` の Enumerator の `to_a`（出力は変わらず、結果の配列に集めたのは閉じた区切り `(chunkAccK _).2`）・`select`・`filter_map`・`partition` は、閉じた区切りを順にブロックに渡したあと RuntimeError で止まる |
| **`Specs.ChunkKeyIndex.runs_of_err` / `program_output`**（と `neg_proc_call`） | 段階74（chunk_key_index.rb）。どんな Integer の配列でも、負の数があれば `e = xs.chunk { |x| x < 0 ? :_neg : x.even? }; e.to_a` は RuntimeError で止まり、出力は変わらない。キーつき `chunk` の `each_with_index`・`filter_map`・`select`・`partition` を使うファイル全体の出力は両モードで証明（`decide +kernel`） |
| **`eqH_arr_plain` / `binopM_arr_eq` / `binop_arr_eq`**（と `PlainV`・`ArrOk`・`eqH_plain`・`eqUnknownH_plain`・`evalBinOp_eq_plain`・`allM_zip_decide`・`allM_congr'`） | 段階75（ArrayEqLemmas.lean）。別の番地の配列どうしで、要素がどれも Integer・true/false・nil・String・Symbol・Integer の Range なら、`==` は中身のリストが等しいかどうか（前提 `ArrOk`: `Array` という名前の Struct も、`Array` への Comparable の include もない） |
| **`hash_find_index_val_call` / `hash_find_index_pair_call`**（と `builtinEnumTarget_hashFindIndexNB`・`structMembersH_append_noMark`・`includedH_append_noMark`・`structMembersH_set_noMark`・`includedH_set_noMark`・`ArrOk.append`） | 段階75（ArrayEqLemmas.lean）。組み込みの Hash の `find_index(obj)` は、組ごとの配列 `[k, v]` と `obj` の `==` が `q k v` を返すなら、`q k v` が真になる最初の組の添字（なければ nil）を返す。`obj` が `[k0, v0]` でキーと値がどれも上の値なら、`(k0, v0)` に等しい最初の組の添字。状態はヒープの末尾が伸びるだけ |
| **`Specs.ArrayEq.same_items_call` / `pair_index_call` / `program_output`** | 段階75（array_eq.rb）。別の番地の Integer の配列で `a == b` は中身が等しいかどうか、Integer の組の Hash で `h.find_index([k, v])` は `(k, v)` に等しい最初の組の添字。配列・入れ子の配列・Struct の `==` と Hash の `find_index([k, v])`・Array の `include?`・`find_index`・`count` を使うファイル全体の出力は両モードで証明（`decide +kernel`） |
| **`enumr_reject_errW` / `enumr_each_with_index_errW` / `enumr_take_while_errW` / `enumr_drop_while_errW`** | 段階76（ChunkErrMoreLemmas.lean）。Enumerator の `%each_pack` が `n` 個を渡したあと例外で止まるなら（`ChunkErrW`）、`reject`・`each_with_index`・`drop_while` も同じ例外で止まる。`take_while` は、渡された値でブロックの値がどれも truthy のとき（途中で `break` しないとき）に同じ例外で止まり、結果の配列には渡された値がすべて入っている |
| **`enumr_chunk_reject_errK` / `enumr_chunk_each_with_index_errK` / `enumr_chunk_take_while_errK` / `enumr_chunk_drop_while_errK`**（と `chunkAccK_length_le`） | 段階76（ChunkErrMoreLemmas.lean。`chunkAccK_length_le` は ChunkRunLemmas.lean）。`chunk` のキーの Proc が、先頭の `ks.length` 個で `ChunkKey`、次の要素で予約された Symbol を返すなら、`chunk` の Enumerator の `reject`・`each_with_index`（添字つき。Spinel のモードでは要素の数 `< 2^63 - 1`）・`take_while`（ブロックがどれも truthy のとき。集めたのは閉じた区切りすべて）・`drop_while` は、閉じた区切りを順にブロックに渡したあと RuntimeError で止まる |
| **`enumr_slice_each_with_index_v` / `enumr_slice_each_with_index`** | 段階76（ChunkErrMoreLemmas.lean）。`chunk_while`・`slice_when` の Enumerator の `each_with_index` は、区切りの配列（`sliceRuns`）を 0 から数えた添字と一緒に順にブロックに渡す（Spinel のモードでは要素の数 `< 2^63 - 1`） |
| **`Specs.ChunkErrMore.odd_runs_err` / `program_output`** | 段階76（chunk_err_more.rb）。どんな Integer の配列でも、負の数があれば `xs.chunk { |x| x < 0 ? :_neg : x.even? }.reject { |k, _v| k }` は RuntimeError で止まり、出力は変わらない。予約された Symbol のキーの `reject`・`each_with_index`・`take_while`・`drop_while` を使うファイル全体の出力は両モードで証明（`decide +kernel`） |
| **`Specs.SliceIndex.program_output`** | 段階76（slice_index.rb）。`chunk_while`・`slice_when` の Enumerator の `each_with_index` を使うファイル全体の出力は両モードで証明（`decide +kernel`） |
| **`eqH_hash_plain` / `binopM_hash_eq` / `binop_hash_eq` / `eqH_hash_self`**（と `HashOk`・`HashSame`・`lookup_mem_snd`・`allM_decide_ok`） | 段階76（HashEqLemmas.lean）。別の番地の Hash どうしで、値がどれも Integer・true/false・nil・String・Symbol・Integer の Range なら、`==` は組の数が等しく左辺のどの組も右辺で同じキーに同じ値が対応しているかどうか（`HashSame`。前提 `HashOk`: `Hash` という名前の Struct も、`Hash` への Comparable の include もない）。同じ番地なら true |
| **`Specs.HashEq.same_map_call` / `program_output`** | 段階76（hash_eq.rb）。別の番地の Hash（値が上の値）で `a == b` は `HashSame` かどうか。Hash どうし・値が配列や Hash の Hash・既定値つきの Hash・Struct のメンバーの Hash の `==` と、Hash の配列の `include?`・`count`・`find_index` を使うファイル全体の出力は両モードで証明（`decide +kernel`） |
| **`arr_index_val_call` / `arr_index_int_call` / `arr_index_call`**（と `builtinEnumTarget_arrIndexNB`・`builtinEnumTarget_arrIndex`） | 段階77（ArrayIndexLemmas.lean）。組み込みの Array の `index(obj)`・`index { ... }`（CRuby では `find_index` と同じ `rb_ary_index`。意味論の本体も `find_index` と同じ `enumFindIndexE`）。`x == obj`（ブロックの形はブロック）が状態を変えずに `q x` を返すなら、`q x` が真になる最初の添字（なければ nil）を返し、状態を変えない。Spinel のモードでは要素の数が `2^63 - 1` より小さいことを前提にする |
| **`arr_delete_int_run` / `arr_diff_run` / `arr_diff_ints` / `arr_uniq_call`**（と `deleteEqE_ints`・`uniqL`・`uniqL_nodup`・`mem_uniqL`・`uniqL_map_int`・`lookup_map_pair`・`heap_set_pair1`・`heap_set_pair2`） | 段階77（ArrayIndexLemmas.lean）。Integer の配列の `delete(n)` は `n` があれば `n` に等しい要素を全部取り除いた列をその番地に書いて `n` を返し、なければ状態を変えずに nil。配列どうしの `a - b` は、要素がどれも Integer・String・Symbol・nil・true・false なら、右辺にない左辺の要素を順に並べた新しい配列。`uniq`（ブロックなし）は、要素がどれも Hash のキーにできる値なら、はじめて出た要素だけを残した列 `uniqL xs`（同じ要素が2度出ず、要素は元と同じ）の新しい配列を返し、ヒープは末尾が伸びるだけ |
| **`Specs.ArrayIndexDelete.pos_call` / `first_above_call` / `remove_call` / `dedup_call` / `without_call` / `program_output`** | 段階77（array_index_delete.rb）。Integer の配列で `xs.index(v)` は `ns.findIdx? (· = v)`、`xs.index { |x| x > t }` は `ns.findIdx? (· > t)`、`xs.delete(v)` は上の形、`xs.uniq` は `uniqL ns`、`a - b` は `ns.filter (· ∉ ms)`。ファイル全体の出力（String・Symbol・入れ子の配列の `delete`、ブロックつきの `delete`・`uniq`、nil・true を含む `-` など）は両モードで証明 |
| **`arr_uniq_blk_call` / `arr_delete_blk_int_call` / `arr_shift_run` / `arr_shift_n_run` / `arr_shift_neg_run`**（と `uniqByL`・`uniqByL_keys_nodup`・`uniqByL_sublist`・`uniqByL_covers`・`uniqByL_id`・`uniqByL_map`・`uniqByL_comp_inj`・`builtinEnumTarget_arrUniq`・`builtinEnumTarget_arrDeleteBlk`） | 段階78（ShiftUniqLemmas.lean）。ブロックつきの `uniq` は、ブロックが状態を変えずに要素 `x` について Hash のキーにできる値 `q x` を返すなら、キーがはじめて出た要素だけを残した列 `uniqByL q xs`（キーは2度出ず、元の列の部分列で、元のどの要素とも同じキーの要素がある）の新しい配列を返し、ヒープは末尾が伸びるだけ。Integer の配列のブロックつきの `delete(n)` は、`n` があればブロックを呼ばずに取り除いて `n`、なければ状態を変えずにブロックの値。`shift` は先頭を取り除いて返し（空なら nil）、`shift(n)` は先頭の `n` 個の新しい配列を返して残りを書き、負の `n` は ArgumentError |
| **`Specs.ArrayShiftUniq.pop_front_call` / `take_front_call` / `drain_sum_call` / `dedup_mod3_call` / `remove_or_call` / `program_output`** | 段階78（array_shift_uniq.rb）。`xs.shift`・`xs.shift(n)` は上の形。`while !xs.empty?; s += xs.shift; end` は Integer の配列の和を返して配列を空にする（途中の和が Integer の範囲に収まり、要素の数が繰り返しの上限より小さいこと）。`xs.uniq { |x| x % 3 }` は `uniqByL (·.fmod 3) ns`（余りは2度出ず、どの要素とも余りの同じ要素がある）、`xs.delete(v) { |x| -1 }` は `v` があれば取り除いて `v`、なければ -1。ファイル全体の出力（nil・true・false をキーにする Hash・`tally`・`group_by`・`uniq` を含む）は両モードで証明 |
| **`enumr_take_while_errStopsW` / `enumr_chunk_take_while_errStopsK`**（と `ChunkErrStopsW`・`arr_chunk_p_errStopsK`・`chunkErrStopsW_fwd`・`arr_chunk_y_errStopsK`・`enumr_chunk_pack_errStopsK`・`enumr_chunk_pack_errStopsKF`） | 段階78（TakeWhileErrLemmas.lean。`ChunkErrStopsW`・`chunkErrStopsW_fwd` は YieldProtocol.lean、`%chunk_p`・`%chunk_y`・`%each_pack` の仕様は ChunkPLemmas.lean・ChunkEachLemmas.lean）。`%each_pack` が `n` 個の値を渡したあと例外で止まり、途中のブロックの `break` を素通りさせるなら（`ChunkErrStopsW`）、Enumerator の `take_while` は、ブロックの値がどれも truthy なら同じ例外で止まり、truthy でない値が来たら例外にならずにそこまでの値の配列を返す。予約された Symbol のキーで止まる `chunk` の Enumerator では、閉じた区切り `rs` でブロックの値の真偽 `sel` がどれも真なら RuntimeError、そうでなければ `rs.takeWhile sel` を表す新しい配列 |
| **`packStopsW_layer` / `chunkErrStopsW_layer` / `enumr_fwd_pack_stops` / `enumr_fwd_each_stops` / `enumr_fwd_pack_errStops` / `enumr_fwd_each_errStops` / `enumr_chunk_each_stopsK` / `enumr_chunk_each_errStopsK` / `enumr_slice_each_stopsF_v`**（と `ChunkPInv`・`chunk_p_step`・`chunk_p_step_reserved`・`arr_chunk_y_unfold`・`arr_slice_y_unfold`・`enumr_fwd_pack_unfold`・`enumr_fwd_each_unfold`・`FwdMeth`・`fwdBlk`・`blockCallEnd`・`chunkRunsK_zip_of_plain`・`chunkYieldsW_of_yields`・`chunkErrW_of_errStopsW`・`ChunkErrStopsW.mono_R`・`heapUpd_part_mono`） | 2026-12-04 の組み直し（YieldProtocol.lean・ChunkPLemmas.lean・ChunkEachLemmas.lean・SliceEachLemmas.lean。docs/decisions/2026-12-04-yield-protocol.md）。受けた値をそのまま `yield` するブロックをつけて1つ下の段を呼ぶ呼び出しは、下の段が「ブロックが番地 `W` を書き換えてよく、`break` で抜けてもよい」形（`PackStopsW`）や「例外で止まるか `break` で止まる」形（`ChunkErrStopsW`）を満たせば、同じ形を満たす。Enumerator の `each`・`%each_pack` は、覚えているメソッドが `%chunk_y`・`%chunk_while_y`・`%slice_when_y` のどれでも、組の配列のそのメソッドの仕様をそのまま引き継ぐ。その当てはめとして、`chunk`・`chunk_while`・`slice_when` の Enumerator の `each` の、ブロックが `break` してよい形（`chunk` は予約された Symbol のキーで例外になる形も）。段階60〜78 の `%chunk_p`・`%chunk_y`・`%each_pack`・`each` の定理は、名前も主張もそのままで、これらの系として証明し直した |
| **`arr_unshift_run` / `arr_prepend_run` / `arr_insert_run` / `arr_insert_none_run` / `insertSortedL_sorted` / `insertSortedL_perm` / `deleteEqE_floats` / `arr_delete_float_run`**（と `arrInsertPos_nonneg`・`arrInsertPos_neg_one`・`arrInsertPos_neg`・`arrInsertPos_small`・`arrInsertAt_le`・`arrInsertAt_length`・`hashKeyOk_float`・`eqlPlain_float`・`contains_map_float`・`evalBinOp_eq_float`） | 段階79（UnshiftInsertLemmas.lean）。`unshift`・`prepend` は引数を順に先頭に足して配列そのものを返し、`insert(i, ...)` は位置 `arrInsertPos`（`-1` は末尾、負は `i + 1 + 長さ`、先頭より前は IndexError）の前に入れる。小さい順の列に `takeWhile (· < v) ++ [v] ++ dropWhile (· < v)` で入れると小さい順のままで、`v :: ns` の並べ替え。NaN でも -0.0 でもない Float は Hash のキーにでき、`-` で値で比べる。NaN を含まない Float の配列の `delete(v)` は `==` で等しい要素を取り除いて最後に取り除いた要素を返す |
| **`Specs.ArrayUnshiftFloat.push_front_call` / `insert_at_call` / `insert_at_small_call` / `insert_sorted_call` / `dedup_f_call` / `drop_f_call` / `remove_f_call` / `program_output`** | 段階79（array_unshift_float.rb）。`xs.unshift(v)`・`xs.insert(i, v)`（`0 ≤ i ≤ 長さ` と IndexError）は上の形。`while i < xs.length && xs[i] < v; i += 1; end; xs.insert(i, v)` は Integer の配列に `insertSortedL` を書く（要素の数が `2^30` 未満で繰り返しの上限より小さいこと）。NaN でも -0.0 でもない Float の配列の `uniq` は `uniqL`、`-` はビットの等しい要素を除いた列、NaN を含まない Float の配列の `delete(v)` は上の形。ファイル全体の出力（Float のキーの Hash・`tally`・`group_by`・ブロックつきの `uniq` を含む）は両モードで証明 |
| **`Specs.ChunkErrMore.short_prefix_call`** | 段階79（chunk_err_more.rb）。`xs.chunk { |x| x < 0 ? :_neg : x.even? }.take_while { |_k, v| v.size < 3 }` は、`xs` に負の数があれば、その前で閉じた区切り `closedNegRuns xs` がどれも長さ3未満なら RuntimeError、そうでなければ例外にならずに先頭から続く長さ3未満の区切りの新しい配列。出力は変えない（要素の数が繰り返しの上限より小さいこと） |
| **`arr_slice_p_core`**（と `sliceAcc_take_cur`・`sliceAcc_take_zero`・`sliceAcc_take_acc_mono`） | 段階80（SliceEachLemmas.lean・SliceModel.lean）。`chunk_while`・`slice_when` の中心の繰り返し `%slice_p` は、先頭 `m` 個までブロックが真偽の値を返し、`m` 番目（`m` が長さ未満のとき）で例外を起こすなら、最後まで回る・`m` 番目の例外で止まる（それまでに閉じた区切りを渡している）・`break` で止まる、のどれか。段階61 の `arr_slice_p_stopsF_v` は主張を変えずにこの系として証明し直した |
| **`arr_slice_p_errStopsF_v` / `arr_slice_y_errStopsF_v` / `enumr_slice_pack_errStopsF_v` / `enumr_slice_each_errStopsF_v` / `enumr_slice_packErrF_v` / `enumr_slice_map_err`**（と `SliceProcErr`・`SliceProcErr.mono`・`SliceProcErr.alloc`・`sliceRF_take_prefix`・`table_proc_call_exc`） | 段階80（SliceErrLemmas.lean）。`chunk_while`・`slice_when` のブロック（Proc）が先頭 `m` 個では値を返し `m` 番目（`0 < m < 長さ`）で例外を起こすとき、Enumerator の `%each_pack`・`each` は break と例外の両方で止まりうる受け渡し（`ChunkErrStopsW`）で、渡すのは先頭 `m` 個で閉じた区切り。`map` はその例外で止まる |
| **`arr_rotate_run` / `arr_rotate_n_run` / `arr_rotate_big` / `arr_rotate_bang_run` / `arr_rotate_bang_n_run` / `arrRotate_length` / `arrRotate_perm` / `arrRotate_getElem` / `arrRotate_arrRotate` / `arrRotate_neg`**（と `rotate_shift_lt`・`rotate_shift_cast`・`arrRotate_nil`・`arrRotate_ext`・`arrRotate_zero`） | 段階80（RotateLemmas.lean）。`rotate`・`rotate(n)` は新しい配列 `arrRotate xs n`（`drop (n mod 長さ) ++ take (n mod 長さ)`）、`rotate!` は同じ列をその番地に書いて配列そのものを返す。`n` が int64 の外なら RangeError。長さは変わらず、並べ替えで、`i` 番目は元の `(i + n) mod 長さ` 番目、`a` と `b` の回転を重ねると `a + b`、`n` と `-n` で元に戻る |
| **`Specs.SliceRaise.run_sizes_call` / `run_sizes_raise` / `turn_call` / `turn_spec` / `turn_back_call` / `program_output`** | 段階80（slice_raise_rotate.rb）。`xs.chunk_while { |a, b| raise ArgumentError, ... if b < 0; a <= b }.map { |r| r.size }` は、要素がどれも 0 以上なら `a <= b` で区切った区切りの長さの列、先頭でない `m` 番目が負で手前が 0 以上なら ArgumentError で止まる（出力は変えない）。`xs.rotate(k)` は `arrRotate`、`ys = xs.rotate(k); ys.rotate!(-k); ys` は `xs` と同じ中身。ファイル全体の出力は両モードで証明 |
| **`Specs.AllNoneIndex.all_over_call` ほか 8 個** | 段階58（all_none_index.rb）。Integer の配列で `xs.all? { |x| x > t }`・`none?`・`find_index` は `ns.all`・`!ns.any`・`ns.findIdx?`、`(lo..hi).all? { |x| x > t }` は `hi < lo ∨ t < lo`、`(lo..hi).find_index { |x| x > t }` は `max lo (t + 1) - lo`（それが範囲の中のとき。でなければ nil）、キーも値も Integer の Hash で `h.all? { |k, v| v > t }`・`none?`・`find_index` は組の列 `ps` の `all`・`!any`・`findIdx?`（前提: 要素の数が繰り返しの上限より小さい） |
| **`Specs.EnumeratorChunk.program_output`** | Enumerator（`each_with_index.map`・`map.with_index`・`each_slice(2).map`・`select.with_index`・`times.map`・`upto(m).with_index`・`each_char.with_index`・Hash の `each.with_index`）・`chunk`・`chunk_while`・`each_cons`・Integer と Float の混ざった配列の `min`・`max`・`sort`（段階50、enumerator_chunk.rb）。全体の出力（両モード。`decide +kernel`） |
| **`Specs.EnumeratorNext.program_output`** | Enumerator の外部イテレータ（`next`・`peek`・`rewind`）と `loop`（段階51、enumerator_next.rb）: `peek` と `next` で2つの配列をマージするメソッド、`each.with_index(1)` の `next` と `rewind`、`times`・`each_char` の Enumerator を `loop` で回す形、`break v` で値を返す `loop` とブロックの中の変数が回るたびに新しくなること、最後の `next` の StopIteration。全体の出力（両モード。`decide +kernel`） |
| **`Specs.DataVec.norm1_found` / `reader_x` / `reader_y` / `norm1_call` / `new_call` / `add_call` / `program_output`** | Data と module の include（段階42、data_vec.rb）。include したモジュールのメソッド `norm1` は Vec2 のメソッド表でモジュールの本体そのものとして見つかり、|x| + |y| を返す（Spinel モードでは int64 に収まる）。`Vec2.new(x, y)` はフィールド `@x`・`@y` の新しいオブジェクト、`add` はメンバーごとの和の新しい Vec2 を返す。全体の出力（両モード。`decide +kernel`） |
| `whileLoop_of_inv_brk` / `whileM_inv_brk_eq` | 実証「to_s と to_i の往復」の補題（`WhileBreakLemmas.lean`）。本体が `break` で抜けることもある while の不変条件（成功して不変条件を保つか、`break` で止まって終わりの性質が成り立つ） |
| **`Specs.IntBase.roundtrip_call` / `roundtrip_rb` / `strToIB_intToS` / `int_to_s_call` / `str_to_i_call` / `int_to_s_rb` / `str_to_i_rb` / `natToS_digits` / `natToS_head` / `strToIB_ten`** | 実証「to_s と to_i の往復」（int_base.rb。`docs/decisions/2026-12-02-int-base-demo.md`）。BalasRuby で書いた `int_to_s(n, base)` は base 進表記 `intToS`（base の数字だけで先頭に 0 がない）を、`str_to_i(s, base)` は `String#to_i(base)` の読み方 `strToIB`（先頭の空白・符号・数字の間の `_` を1つ。接頭辞 0x などは読まない）を返し、**2 ≤ base ≤ 36 なら `str_to_i(int_to_s(n, base), base)` は n**（CRuby モードではどんな n でも、Spinel モードでは n の絶対値が int64 に収まるとき）。10 進の `strToIB` は意味論の組み込みの `String#to_i` と同じ値（`0d` の接頭辞を除く）。ファイル全体の出力（両モード。`decide +kernel`） |
| `BlockRun.BlockRunOk` / `blockRunOk_of_tame` / `tame_good` / `evalBinOp_noOut` | 実証「Integer#times の裏づけ」の補題（`BlockRunLemmas.lean`）。ブロックの本体が「正常・`next`・`break` で終わるなら `frames` を変えず、この呼び出しの印の `brkOut`・`retOut` を出さない」こと（`BlockRunOk`）を、リテラル・変数・代入・演算・`if`・並び・`&&`・`||`・`!`・`puts`・式展開・`next`・`break`・`return` でできた本体（`tame`）について証明。純粋な計算（`evalBinOp` など）は呼び出しの印を出さない |
| **`Specs.IntTimes.int_times_call` / `int_times_eq_times` / `int_times_eq_times_tame`** | 実証「Integer#times の裏づけ」（int_times.rb。`docs/decisions/2026-12-02-int-times-demo.md`）。CRuby 4.0.4 の numeric.rb の `Integer#times` を写した `int_times(n) { ... }` は、意味論が Lean で直接定めた組み込みの `n.times { ... }` と**同じ結果**（出力・`break`・`next`・ブロックの中の `return`・例外を含む。式の段階では十分大きなすべての fuel で `eval` が等しい）。前提: ブロックの引数は 0 個か 1 個、Spinel モードでは n ≤ int64Max、ブロックの本体が `BlockRunOk`（`tame` の範囲なら自動で成り立つ）。`timesNext_indep`: 組み込みの次の値は状態を見ない（受け手の変数を書き換えても回数は変わらない）。ファイル全体の出力（両モード。`decide +kernel`） |
| **`Specs.DateJd.g2jd_jd2g` / `jd2g_g2jd` / `jd2g_valid` / `jd_roundtrip_call` / `civil_roundtrip_call` / `jd_roundtrip_rb` / `valid_civil_rb` / `leap_call` / `days_call` / `valid_call` / `g2jd_call` / `jd2g_call` / `jd_to_gregorian_valid_call`** | 実証「暦の往復」（date_jd.rb。`docs/decisions/2026-12-02-date-jd-demo.md`）。Spinel の `packages/date/date/core.rb` のグレゴリオ暦の計算を写した BalasRuby のメソッドは、同じ式の Lean の仕様（`leapB`・`dim`・`Valid`・`g2jd`・`jd2g`）を返し、仕様の上で**どんな整数の通日でも 通日 → 年月日 → 通日 が元に戻り**、**有効な年月日なら 年月日 → 通日 → 年月日 が元に戻り**、通日から作った年月日は有効。Ruby の `jd_roundtrip(jd)` は jd を返して出力し（Spinel モードでは \|jd\| ≤ 10^15）、`civil_roundtrip(y, m, d)` は有効な年月日なら `[y, m, d]` の配列を返す（Spinel モードでは \|y\| ≤ 10^12）。`callsProgram_correct_heap`: 呼び出しがヒープにオブジェクトを作ってもよい版の `callsProgram_correct`。ファイル全体の出力（両モード。`decide +kernel`） |
| `floatFloorCeilN_pos` / `floatFloorCeilDigits_some` / `intFloorPow10_spec` / `intCeilPow10_spec` / `floatFloor_neg_cruby` / `floatCeil_neg_cruby` ほか | 段階13（Float の `floor(n)` / `ceil(n)`、`docs/decisions/2026-12-01-fuzz-proc-float-floor.md`）の補題（`FloorCeilLemmas.lean`）。1 ≦ n ≦ 22 の `floor(n)` / `ceil(n)` はどのモード・どの Float でも Float を返す。CRuby モードの負の桁数は floor / ceil で Integer にしてから `10^k` の倍数に切り捨て / 切り上げ、結果は元の値との差が `10^k` 未満の `10^k` の倍数 |
| **`Specs.FloorCeil.floor_to_call` / `ceil_to_call` / `bracket_call` / `total_ceil_call` / `floor_435` / `floor_435_naive` / `total_ceil_01_3` / `ceil_neg_004` / `program_output`** | floor_ceil.rb。`floor_to(x, n)`・`ceil_to(x, n)` は `x.floor(n)`・`x.ceil(n)` の値、`bracket(x, n)` は 1 ≦ n ≦ 22 で `"lo <= x <= hi"`、`total_ceil(price, qty)` は `(price * qty.to_f).ceil(2)`。`4.35.floor(2)` は `4.35`（補正なしなら `4.34`）、`0.1 * 3` の2桁の切り上げは `0.31`、`-0.04.ceil(1)` は `-0.0`（`decide +kernel`）。ファイル全体の出力は両モードで証明 |
| `callBlockO_brkOut` / `yieldBlkO_brk` / `yieldBlkO_ok` / `table_block_call_error` / `whileM_of_inv'` / `handleO_error_other` ほか | 段階7（block_given?・next・break、`docs/decisions/2026-11-30-block-control.md`）の仕様の証明の補題（`BlockCtlLemmas.lean`）。`break` が `brkOut` になってブロックを渡した呼び出しで値になること、本体が途中で止まる while の不変条件 |
| **`Specs.SearchBreak.each_below_run` / `index_of_found` / `index_of_missing` / `sum_below_block` / `sum_below_plain` / `odd_sum_spec` / `program_output`** | search_break.rb。`each_below` はブロックについての不変条件から結果を出す高階の仕様（ブロックが途中で `break` などで止まる場合を含む）、`index_of` は `break` で探索をやめて最初の位置か nil を返す、`sum_below` は `block_given?` でブロックの値の和か `0 + ... + (n - 1)` を返す、`odd_sum` は `next` で偶数を飛ばした和。ファイル全体の出力は両モードで証明 |
| `table_proc_call` / `table_lambda_call` / `table_procArg_call` / `dispatch_proc` / `cassign_cell` / `cellRead_cell` ほか | 段階8（Proc、`docs/decisions/2026-11-30-proc.md`）の仕様の証明の補題（`ProcLemmas.lean`）。Proc の呼び出しを、Proc の環境に引数を束縛した本体の実行に書き換える。`&blk` を受け取るメソッドの呼び出し。とらえられる変数（セル）の読み書き |
| **`Specs.ClosureCounter.make_counter_run` / `inc_call` / `get_call` / `counter_shared` / `apply_each_run` / `apply_each_inc` / `program_output`** | closure_counter.rb。`make_counter(s)` はセル1つとそれを参照する2つの Proc を作り、**`inc` を `ds` の順に呼んだ後の `get` は `s + ds.sum`**（2つのクロージャが変数を参照で共有する）。`apply_each(xs, &f)` は Proc を要素ごとに呼ぶ高階の仕様で、`&inc` を渡すとカウンタに和を足す（途中の和が Integer の範囲に収まるとき）。ファイル全体の出力は両モードで証明 |
| **`Specs.Stack.stack_new` / `stack_push` / `stack_pop` / `stack_peek` / `stack_empty` / `stack_size` / `stack_sum` / `program_output`** | stack.rb の `Stack`（配列を中に持つ、ヒープに置くクラス）。各メソッドはリストの操作どおりに動き、スタックの2つの番地以外を変えない。ファイル全体の出力は両モードで証明 |

主張は `Correct.lean`（`docs/decisions/2026-11-29-codegen-theorem-statement.md`、
`docs/decisions/2026-11-29-general-recursion-dsl.md`）。`RecFn` の2本と `GenFn` の3本（範囲外の定理を含む）は凍結済み（`docs/decisions/2026-11-29-freeze-gen-theorems.md`）。
統一版の2本（`GenCodegenCorrect` / `GenCodegenExact`）は、この3本を弱めずに含む形で 2026-11-30 に足した（`docs/decisions/2026-11-30-unify-gen-theorems.md`）。
`RecFn` の統一版の2本（`CodegenCorrect` / `CodegenExact`）も同じ形で足した。`RecFn` の範囲条件は、正格版の `InRange` だと
境界の定理が偽になるので、Ruby と同じ評価順の `InRangeLazy` を使う（`docs/decisions/2026-11-30-recfn-lazy-range.md`）。

持ち上げの2本（`LiftMethodCorrect` / `LiftProgramCorrect`）は 2026-11-30 に足した（`docs/decisions/2026-11-30-ruby-lift.md`）。
中身は `GenCodegenCorrect` の言い直しで、既存の主張は変えていない。この2本も凍結済み（2026-11-30 ユーザー承認）。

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

段階9（2026-11-30、`docs/decisions/2026-11-30-float-mod-round.md`）で、これまで `outOfModel` だった Float が絡む `%` と、Float の `round` に Integer を1つ渡す形に
評価器の枝を足した（`floatBinOp` はモードを引数に取るようにした）。`Correct.lean` の主張の文面は変えていない。ほかのプログラムの振る舞いは同じ。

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

段階15（2026-12-01、`docs/decisions/2026-12-01-do-while-round15.md`）で `Expr` に `doWhile` を足した（評価器は本体を1回評価してから `whileLoop` に進む）。
`denote_correct` などの証明に場合を足しただけで、`Correct.lean` の主張の文面と凍結した主張は変えていない。15 桁以上の `Float#round(n)` は、
これまで `outOfModel` だった CRuby モードの場合に値を与えた（`floatRoundDigits` は `Option` を返さなくなった。Spinel モードは引き続き対象外）。

段階14（2026-12-01、`docs/decisions/2026-12-01-block-return.md`）で `Error` に `retOut`・`brkProc`・`retProc` を足し、`yield` で呼ばれるブロックと proc の本体の
`return`（段階12の `noRetO` で対象外にしていたもの）と proc の `break`（段階8の `procBreakError`）に意味を与えた。`Correct.lean` の主張の文面は変えていない
（全称の主張は強めの方向）。`DenoteProof.lean` は `retToO`・`homeO` を通す補題を足し、`callProc`・`sendProc` の枝を `homeO` の分だけ延ばした。
既存の定義のうち振る舞いが変わるのは、`yieldBlkO`・`invokeProcO`（`return` と proc の `break`）、`callBlockO`（`retOut`）、`callProc`・`sendProc` の評価
（`&blk` に書いたブロックなら `homeO`）、`RunResult.adjust`（while・ブロック・Proc を含むプログラムで、トップレベルまで来た `ret`・`brkProc`・`retProc` を読み替える
`topError`）。段階13までのプログラムで結果が変わるのは、これまで `outOfModel` だったものだけ。`evalSend` には、これまで `outOfModel` だった Integer の
`floor`・`ceil`・`round`・`truncate`（引数なしと桁数1つ）と Float の `truncate` の枝を足した。
凍結していない補題のうち、`runProgram_of_noWhile`（`Eval.lean`）は主張を変えずに証明を直し、`yieldBlkO_cons`（`YieldLemmas.lean`）は右辺を `noRetO` から
`retToO` を通す形にした（定義を展開した形を言い直しただけ）。

段階10（2026-12-01、`docs/decisions/2026-12-01-logic-case.md`）で `Expr` に `andOp`・`orOp`・`notOp`・`caseWhen` を（`CasePat` は Integer と String のリテラル）足した。
`Correct.lean` の主張の文面は変えていない（全称の主張は強めの方向）。`DenoteProof.lean` に本体の並びについての `eval_of_denote_openList` を相互再帰で足した。
既存の定義の振る舞いは変えていない。

段階8（2026-11-30、`docs/decisions/2026-11-30-proc.md`）で `Expr` に `cvar`・`cassign`・`procLit`・`callProc`・`sendProc` を、`HeapObj` に `cell`・`proc` を、
`MethodDef` に省略できる `blockParam`（既定 `none`）を足した。`Correct.lean` の主張の文面は変えていない（全称の主張は強めの方向）。既存の定義のうち
`invokeO`（名前がメソッド表にも `blockName` にもないときに `procArgName`・`procCallName` を見る）と `dispatchO`（クラス `"Proc"` の参照の `call`）は、
段階7までのプログラムでは作れない名前と値のときだけ振る舞いが変わる。`liftMethod` は `blockParam` を持つメソッドを持ち上げない（`liftMethod_sound` の主張は同じ）。
凍結していない補題 `dispatch_ref`（`HeapLemmas.lean`）に「クラスが `"Proc"` でない」前提を足した（使っている所はない）。

`DenoteCorrect` / `RunDenoteCorrect` は 2026-11-30 に足した新しい主張（`docs/decisions/2026-11-30-rubym.md`）。既存の主張は変えていない。
`runProgram` の定義に Spinel の昇格の後処理を足したが、`while` を含まないプログラムでは何もしない（`runProgram_of_noWhile`）ので、
凍結済みの主張の意味は変わらない（`docs/decisions/2026-11-30-while.md`）。この2本も凍結済み（2026-11-30 ユーザー承認）。

`GenFn` のモデル（`GenFn.denoteM`）は深さの上限つきの部分関数で、DSL の小さなインタプリタ。
モデルそのものが意図どおりかは、具体的な関数ごとに素朴な Lean の関数との一致を証明して確かめる（今は fib と gcd）。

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
| サブセット内のランダムなプログラムでの振る舞い | `harness/fuzz.rb`（docs/decisions/2026-11-29-fuzzer.md）が型の付くランダムなプログラムを CRuby・Spinel・Lean(cruby)・Lean(spinel) で実行して分類し、不一致を縮小する。`make check` では固定シードの 60 本（`fuzz-smoke`）。プログラム生成器の AST と Prism での再パース結果の一致も毎回確かめる。段階13から Proc（とらえた変数を共有する proc / lambda、`call`、`&b` を受け取るメソッドとブロック・`&q` での呼び出し、lambda の `return`）も作り、とらえる変数の解析（`cvar` / `cassign`）を生成器の側でも行って Prism の結果と照合する（2026-12-01 に Proc を含むプログラム 1100 本で新しい種類の不一致なし）。段階14から、yield で呼ばれるブロックの `return (e) if c`、`&b` のブロックの `break (e) if c`、`((e) % 10**15).floor(-k)` などの Integer の丸めも足す（2026-12-01 にシード 41 の 300 本とシード 42 の Proc ありの 300 本で新しい種類の不一致なし）。段階15から、3割くらいのプログラムに `begin w -= 1; ...; end while (w > 0)`（か `until`）も足す（2026-12-01 にシード 41 の 300 本で新しい種類の不一致なし）。段階16から、3割くらいのプログラムに、proc の `return (e) if c` を使うメソッドと、その proc を受け取って呼ぶメソッドも足す（2026-12-01 にシード 41 の 300 本で新しい種類の不一致なし。シード 42 の Proc ありの 300 本で Spinel のコンパイルエラーが1件。段階17で手で縮め、2つの Spinel のバグ `yield-block-return-nilable`・`proc-arg-yield-poly` に分類した）。段階17から、3割くらいのプログラムに Integer のキーの Hash のリテラル・`fetch`・`size`・`[]=`・`delete`・`each do |k, v|` も足す（2026-12-01 にシード 41 の 60 本・シード 43 の 120 本・シード 42 の Proc ありの 60 本で、新しい Spinel のバグ `hash-fetch-nilable-default` を1件見つけて分類。ほかに新しい種類の不一致なし）。段階18から、3割くらいのプログラムに Integer の配列と Hash の `sum`・`sum { }`・`select { }.sum`・`reject { }.sum`・`h.map { }.sum`・`h.select { }.size`・`h.sum { }` も足す（2026-12-01 にシード 7・11 の 400 本で、新しい Spinel のバグを2件（`hash-fetch-default-lazy` は分類、空の `{}` のコンパイル拒否は生成を避けた）見つけた。ほかに新しい種類の不一致なし）。段階19から、`a.count`・`a.count { }`・`h.count { |k, v| }`・`a.min`・`a.max`・`a.sort[0]`・`a.inject { |x, y| }`・`a.inject(1) { |x, y| }` も足す（2026-12-01 にシード 7・11 の 400 本で段階19 のメソッドによる不一致なし）。段階20から、`a.each_with_index { |x, y| e }.size` と、Hash をそのまま出す `puts(h)` も足す（2026-12-01 にシード 7 の 150 本・シード 11 の 250 本で段階20 による不一致なし）。段階21から、配列をそのまま出す `puts(a)` と、配列と Hash を入れ子にした配列の `to_s` も足す（2026-12-01 にシード 21・22 の 400 本で段階21 による不一致なし。シード 22 の 45 本目に段階21 と関係のない未分類の差 `nil % x` の例外クラスが1件。段階22 で手で縮め、Spinel のバグ `binop-nil-arg-checked-first` に分類した。段階22 で同じシードの 120 本を流し直して新しい種類の不一致なし）。段階29から、整数の式の途中に `p(e)` も 4% くらい挟む（2026-12-01 にシード 1〜5 の 300 本で新しい種類の不一致なし） |
| `harness/ast.rb` が手で写している表と、レシーバなしの呼び出しの読み方が頼る表（2026-12-04。docs/decisions/2026-12-04-receiverless-calls.md） | `harness/tables_check.rb`（`make check` の `tables-check`）が、(1) 生成物 `harness/core_methods.rb`（Object・Kernel・main が持つメソッドの名前と、self になりうる組み込みのクラス・モジュールが Object より手前で持つメソッドの名前）が、固定した CRuby を何も読み込まずに起動して調べた結果と一致すること、(2) `harness/ast.rb` の `EXC_CLASSES`・`IS_A_CLASSES`・`OPEN_CLASSES`・`GEN_NAMES` が意味論の定義（`spinel-sem tables` が出す。例外クラスは `isExcClass`、ほかは `builtinClassNames`・`openableClasses` と `builtinMethodNames`・`primEnumrNames`・`structGenNames`）と一致し、`TOP_RESERVED` が意味論の `reservedMethodNames` を含むこと、(3) `harness/implicit_calls_probe.rb` が固定した CRuby で実測した「Ruby が値に暗黙に問い合わせる名前」（意味論が組み込みの値に持つメソッドと演算子を、52 種類の値・引数 0〜3 個・ブロック 12 通りで総当たりし、構文の形も流す。いまは 18 個）が、どれもトップレベルに定義できない名前であることを確かめる。実測は総当たりの範囲の中でしか言えない |

比較するのは stdout・終了ステータス・例外クラス。

### 意味論の Integer（docs/decisions/2026-11-29-minimal-subset.md）

- **CRuby モード**: 多倍長（Lean の `Int`）
- **Spinel モード**: 符号付き64bit。`+ - * / %` と単項 `-` の結果が範囲外なら `RangeError`。
  `/` `%` は両モードとも床除算
- **Spinel モードの意味論の対象外**: int64 を超える整数リテラル（Spinel は Bignum にする）。評価器は `outOfModel` を返す。
- **Spinel の「増えるローカル変数の自動 Bignum 昇格」も意味論の対象外**（docs/decisions/2026-11-30-while.md）:
  Spinel モードで `while` を含むプログラムが整数のオーバーフロー（`RangeError`）を起こしたら `outOfModel` にする
  （`spinelPromotion`）。どの変数が昇格するかは Spinel の静的解析しだいなので、意味論では真似ない。
  `while` を含まないプログラムでは昇格は起きないことを確かめたが、証明やテストで保証しているわけではない

### 意味論の String（docs/decisions/2026-11-30-string.md）

- 不変で ASCII だけ。ASCII でない文字列リテラルは `ast.rb` が読まず、意味論も `outOfModel`
- 入れたのは リテラル、式展開、`+`（連結）、`==` / `!=`、`length`、`[]`（Integer 1つ）、`Integer#to_s`、`String#to_i`（10進）。
  Ruby にあっても範囲外の組（`String#*`、比較、`nil.to_s`、`s[i, n]` など）は `outOfModel`
- `puts` は改行で終わる文字列に改行を足さない（`Value.putsLine`）
- **`String#to_i` の Spinel モードの対象外**: `0d` / `0D` の接頭辞（CRuby は10進の接頭辞として読み、Spinel は 0）。
  int64 を超える値は、Spinel と同じく Spinel モードで `RangeError`
- テストプログラム: `string_basic.rb`、`string_to_i.rb`、`string_type_error.rb`、`string_int_type_error.rb`、`string_nil_index.rb` と
  目標プログラム `fizzbuzz.rb`、`digits_str.rb`、`palindrome.rb`

### 意味論の値オブジェクト（docs/decisions/2026-11-30-value-object.md）

- ヒープも同一性もない値 `Value.obj`。継承・再オープン・入れ子のクラス・予約したメソッド名・組み込みのクラス名は扱わない
- インスタンス変数への代入は initialize の中だけ。initialize の中の `self`、オブジェクト同士の `==`、オブジェクトの `puts` / 式展開、
  クラスに書いていないメソッドの呼び出しは `outOfModel`
- **Spinel モードの対象外**: 定義より前の `C.new`（Spinel はコンパイル時にクラスを解決するので NameError にならない）
- テストプログラム: `object_basic.rb`、`object_arity.rb`、`object_overflow.rb`、`object_undefined_class.rb` と目標プログラム `fraction.rb`、`linked_list.rb`

### 意味論のヒープ・Array・ブロック（docs/decisions/2026-11-30-heap-array-block.md）

- ヒープは番地の並び（消さない）。`attr_writer` / `attr_accessor` があるか、initialize の外でインスタンス変数に代入するクラスだけヒープに置き、
  ほかは段階3の値オブジェクトのまま
- Array は `size`・`length`・`[]`・`[]=`・`push`・`pop` だけ。異なる配列同士の `==`（要素で比べる）と、ほかのメソッドは `outOfModel`
  （段階75 で、異なる配列同士の `==` は要素で比べるようにした。両方が NaN の Float と、Comparable を include したクラスのオブジェクトを
  比べる組だけ `outOfModel`。`docs/decisions/2026-12-03-array-eq.md`。テストプログラム `array_eq.rb`。段階76 で、異なる Hash 同士の
  `==` も組で比べるようにした。`docs/decisions/2026-12-03-hash-eq.md`。テストプログラム `hash_eq.rb`）
- 段階77 で、`index`（`find_index` と同じ本体）・`delete`（ブロックなしは `rb_ary_delete` と同じく `e == x` で比べ、Float を含む比べ方は
  `outOfModel`。ブロックつきは見つからないときだけブロックを呼ぶ）・ブロックつきの `uniq`（要素が1つ以下ならブロックを呼ばずに写し）・
  配列どうしの `-`（要素がどれも Integer・String・Symbol・nil・true・false のときだけ。ほかは `outOfModel`）を足した。
  `docs/decisions/2026-12-03-array-index-delete-uniq.md`。テストプログラム `array_index_delete.rb`
- ブロックは `each`・`map`・`times` に渡す、外に出ないものだけ。引数は0個か1個
- テストプログラム: `array_basic.rb`、`array_index_error.rb`、`block_basic.rb`、`object_mutable.rb` と目標プログラム
  `binary_search.rb`、`insertion_sort.rb`、`stack.rb`

### 意味論の yield（docs/decisions/2026-11-30-yield.md）

- ユーザー定義のクラスのメソッドに、外に出ないブロックを渡せる（`yield` で呼ぶ）。`block_given?`・`&blk`・`proc` / `lambda`・`next` / `break` は読まない
- ブロックなしで呼んだメソッドの `yield` は LocalJumpError。`yield` に配列を1つ渡し、ブロックの引数が2つ以上なら分解する（CRuby・Spinel とも確認）
- **BalasRuby の外**: ブロックを使って自分を再帰で呼ぶメソッド。Spinel はコンパイルしない（制約。バグではない）が、意味論は検出せず CRuby と同じ結果を返す
- テストプログラム: `yield_basic.rb`、`yield_no_block.rb`、`yield_splat.rb`、`yield_heap.rb`、`yield_recursive.rb`（`spinel-refuses`）と目標プログラム `bag.rb`

### 意味論の block_given?・next・break（docs/decisions/2026-11-30-block-control.md）

- `block_given?`、ブロック（組み込み・`yield` で呼ぶもの）と while の中の `next` / `break`（値は0個か1個）、トップレベルの `def` へのブロックつきの呼び出し。
  `next` / `break` をブロックと while の外に書くと `harness/ast.rb` が `Unsupported` にする。`&blk`・`proc` / `lambda`・`return`・`redo` は読まない（`&blk`・Proc は段階8、`return` は段階12で足した）
- **CRuby と Spinel で一致を確かめたこと**（2026-11-30）: `each`・`map`・`times`・while の `next` / `break`（値つきを含む）、`yield` で呼ばれたブロックの
  `break` が「そのブロックを書いた呼び出し」だけを終えること（入れ子を含む）、`block_given?`、トップレベルのメソッドの `yield` とブロックなしの LocalJumpError
- **段階5との違い**: ブロックを使って自分を再帰で呼ぶ **トップレベルの** メソッドは Spinel もコンパイルする（コンパイルしないのはクラスのメソッドだけ）
- `yield` で呼ばれたブロックの `break` の行き先は `frames` の長さで決める（意味論の設計。差分テストで確かめた）
- テストプログラム: `block_control.rb`、`block_nested_break.rb`、`block_given_top.rb` と目標プログラム `search_break.rb`

### 意味論の Proc（docs/decisions/2026-11-30-proc.md）

- `proc { }`・`lambda { }`・`Proc.new { }`・`->(x) { }`、`p.call(...)`、`def m(&blk)`、`m(args) { ... }`（`m` が `&blk` を受け取るとき）、`m(args, &p)`。
  Proc の本体が参照する外側の変数は、Proc を作る時点でヒープのセルに移す（とらえられる変数は `harness/ast.rb` が Prism の depth から決める）
- **CRuby と Spinel で一致を確かめたこと**（2026-11-30）: 変数を参照でとらえること（作った後の代入も見える、2つの Proc が同じ変数を共有する、
  メソッドから返した Proc がメソッドの変数を持ち続ける、`times` のブロックの引数は回ごとに別の変数、while の中の変数は1つ）、proc の引数の数のゆるさと配列1つの分解、
  lambda の引数の数の ArgumentError、`next` で Proc の値を返すこと、lambda の `break`、`&blk` の受け渡し、インスタンス変数を読み書きする Proc
- **意味論の対象外**: 段階8〜13 は proc の `break`（CRuby・Spinel とも LocalJumpError か、`&blk` で渡したブロックなら呼び出しから抜ける）。
  段階14（`docs/decisions/2026-12-01-block-return.md`）から、`&blk` に書いたブロックの `break` はその呼び出しの値、受け止められない `break` は LocalJumpError、
  `&blk` に書いたブロックの `return` は呼び出しを書いたメソッドから戻る（トップレベルならプログラムを終える）。
  段階16（`docs/decisions/2026-12-01-proc-return-home.md`）から、`proc { }` で作った Proc の `return` も、作ったメソッド（か lambda）が動いていればそこから戻り、
  終わっていれば LocalJumpError、トップレベルで作ったものはプログラムを終える（呼び出しの印で決める）。Spinel モードでは、本体に `return` を含む proc を書いた
  Proc（`&blk` に渡すブロックを含む）の呼び出しを対象外にする（Spinel は proc・lambda の本体の中で作った proc の `return` をその proc から戻るだけにする。
  `reports/2026-12-01-nested-proc-return.md`）。`nil.call`、
  Proc の `call` 以外のメソッド、組み込みのメソッド（`each` など）に `&p` で渡すこと、値オブジェクトの initialize の中で Proc を作ること
- **読まないもの**（`harness/ast.rb` が `Unsupported`）: Proc の本体の `yield` と `block_given?`、`&blk` を受け取るメソッドの `yield` と `block_given?`、
  名前のない `&`
- **CRuby と Spinel の差**: Proc / lambda の本体の `block_given?` は、CRuby では外側のメソッドのブロックの有無、Spinel ではいつも false
  （`reports/2026-11-30-block-given-in-proc.md`。BalasRuby は読まないので、テストプログラムには入れていない）
- テストプログラム: `proc_basic.rb`、`proc_lambda_arity.rb`、`proc_object.rb` と目標プログラム `closure_counter.rb`。
  段階13からランダム差分テストも Proc を作る（`docs/decisions/2026-12-01-fuzz-proc-float-floor.md`）

### 意味論の Float（docs/decisions/2026-11-30-float.md）

- 値は Lean のコアの IEEE 754 binary64 の論理モデル `Float.Model`（`@[extern]` を使わない定義）。両モードで同じ（Spinel モードでも Float はあふれず Infinity）
- 入れたのは リテラル（ソースの10進表記を意味論が正しく丸める）、`+ - * /`（Integer と混ざってよい。Integer は round-to-nearest-even で Float に）、
  比較（Integer と Float は正確に比べる）、単項マイナス、`Integer#to_f`、`Float#to_f`・`to_s`・`to_i`・`floor`・`ceil`・`round`（引数なし）
- **`Float#to_s` は自前の実装**（往復できる最短の数字の並びと、Ruby の固定小数点 / 指数表記の切り替え）。正しさは証明しておらず、差分テストで確かめる
- 段階9（docs/decisions/2026-11-30-float-mod-round.md）で `%`（CRuby の `flodivmod`。右辺が 0 なら ZeroDivisionError）と `round(ndigits)`
  （CRuby の `flo_round` と `round_half_up`）を足した。Spinel モードの負の桁数、
  Spinel モードで 0 でない値が `-0.0` になる場合は対象外。`**`・`Math`・文字列との変換などは読まない
- 段階15（docs/decisions/2026-12-01-do-while-round15.md）で、`round` の桁数が 15 以上で有理数の計算に入る場合（段階9では対象外）を、
  CRuby モードでは CRuby の `rb_flo_round_by_rational` の計算の手順（有理数の四捨五入、約分した分子・分母を Fixnum / Bignum で分ける
  `rb_int_fdiv_double`、BDIGIT 32 ビットの `big_fdiv_int`）を写して定めた。`big2dbl` は最近接偶数への丸めとして写す（bignum.c を読んで確かめた。
  差分テストでも確かめる）。Spinel モードでは対象外（Spinel は10進の文字列に直して丸める別の計算で、CRuby と違う値になることがある。
  `reports/2026-12-01-float-round-15-digits.md`）。テストプログラム: `float_round_digits15.rb`（known-diff）
- 段階13（docs/decisions/2026-12-01-fuzz-proc-float-floor.md）で `floor(ndigits)` / `ceil(ndigits)`（CRuby の `rb_float_floor` / `rb_float_ceil`。floor は `x * 10^n` の丸めの誤差を上に直し、
  ceil は直さない）を足した。23 以上の桁数（`10^n` が倍精度で正確でない。判定でそのまま / `0.0` になるものを除く）、Spinel モードの負の桁数
  （Spinel は `round(n)` と同じく倍精度で計算する）、`-n > 400` は対象外。正の桁数は Spinel も同じ式で、`-0.0` もそのまま（`round(n)` と違う）。
  テストプログラム: `float_floor_ceil_digits.rb`、`float_floor_ceil_domain.rb`、`float_floor_ceil_neg_digits.rb`（known-diff）と目標プログラム `floor_ceil.rb`
- **CRuby と Spinel の差（段階9）**: `%` の符号の合わせ方（積 `y * mod` がアンダーフローすると CRuby は合わせない。意味論はモードごとに合わせる）、
  負の桁数の `round`（Spinel は倍精度で計算。`reports/2026-11-30-float-round-negative-digits.md`）、
  桁数がリテラルの `round(n)` の `-0.0`（Spinel は `0.0`。`reports/2026-11-30-float-round-literal-digits-negative-zero.md`）、
  型が決まらない値（poly）の `round(n)` の補正なし（`reports/2026-11-30-float-round-poly-receiver.md`）
- **CRuby と Spinel の差**: int64 に収まらない `to_i`・`floor`・`ceil`・`round` は CRuby が多倍長、Spinel が `RangeError`。意味論はモードごとに合わせる
- テストプログラム: `float_basic.rb`、`float_special.rb`、`float_domain_error.rb`、`float_type_error.rb`、`float_compare_error.rb`、`float_to_i_big.rb` と
  目標プログラム `newton_sqrt.rb`、`stats.rb`

### 意味論の `&&`・`||`・`!`・`case/when`（docs/decisions/2026-12-01-logic-case.md）

- `&&`・`||`（`and`・`or`）は短絡評価で、値は Ruby と同じく片方の値そのもの。`!`（`not`）は truthy の否定。`!` はクラスで定義できない
- `case/when` のパターンは Integer と String のリテラルだけ（`===` が `==` と同じ）。主語は1回だけ評価し、パターンは上から左から照合する
- 複合代入（`+= -= *= /= %=`・`||=`・`&&=`）は意味論に形を足さず、`harness/ast.rb` が読み替える（下の信頼する基盤を参照）
- テストプログラム: `logic_ops.rb`、`case_when.rb`、`op_assign.rb`、`op_assign_overflow.rb`、`case_big_pattern.rb` と目標プログラム `calendar.rb`。
  ランダム差分テストも `&&`・`||`・`!`・`case/when`・`op=` を作る（2026-12-01 にシード 10・11 の 800 本で新しい分類なし）

段階17（2026-12-01、`docs/decisions/2026-12-01-hash.md`）で `Expr` に `hash`、`HeapObj` に `hash`（組・既定値・each の数）を足した。
`Correct.lean` の主張の文面と凍結した主張は変えていない（`DenoteProof.lean` は `hashEntryBlk_congr` / `hashEachO_congr` などを足して枝を延ばしただけ）。
振る舞いが変わるのは、これまで `outOfModel` だったもの（Hash のリテラル・`Hash.new`・Hash へのメソッド呼び出し）と、ブロックの引数の数の判定
（`blockO`。引数が2つのブロックに値を2つ渡す形を足した）だけ。凍結していない補題 `dispatch_ref`（`HeapLemmas.lean`）に、クラス名が "Hash" でない前提を
自動で示す既定の引数として足した（呼び出し側は変えていない）。

### 意味論の Hash（docs/decisions/2026-12-01-hash.md）

- キーは Integer と String だけ（段階38 で Symbol、段階78 で nil・true・false、段階79 で NaN でも -0.0 でもない Float を足した。ほかのキーは意味論の対象外）。組は挿入順、既存のキーへの代入は位置を変えない。リテラルは既定値・k1・v1・k2・v2 の順に評価し、リテラルの既定値は nil
- `[]`・`[]=`・`size`・`length`・`empty?`・`key?`・`has_key?`・`include?`・`member?`・`fetch`（キーがなければ `KeyError`）・`fetch(k, d)`・`delete`・`keys`・`values`・`each`・`each_pair`
- `each` の数（Ruby の `iter_lev`）を Hash に持たせ、`each` の間に新しいキーを足すと `RuntimeError`（CRuby と Spinel で確認）。`each` の中の `delete` は意味論の対象外
- **意味論の対象外**: 違う Hash どうしの `==`、Hash を左に置く演算子、`puts h`・式展開、Enumerable のメソッド（`map`・`select` など）
- テストプログラム: `hash_basic.rb`、`hash_fetch_missing.rb`、`hash_add_in_each.rb`、`hash_misc.rb`、`hash_each_return.rb`、`hash_fetch_nilable_default.rb`（`spinel-bug`）と目標プログラム `tally.rb`。
  ランダム差分テストも Integer のキーの Hash のリテラル・`fetch`・`size`・`[]=`・`delete`・`each do |k, v|` を作る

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

段階57（2026-12-03、`docs/decisions/2026-12-03-range-hash-find.md`）で、組み込みの Range・Hash の `find`・`any?` の一般の仕様
（`RangeHashFindLemmas.lean`）を証明した。意味論・`harness/ast.rb`・凍結した主張は変えていない。どれも**意味論の定義についての証明**で、
信頼する基盤は増えも減りもしていない。

2026-12-04 の組み直し（`docs/decisions/2026-12-04-yield-protocol.md`）で、段階60〜78 の `chunk`・`chunk_while`・`slice_when` の Enumerator の
補題のファイルを、約束ごと（`YieldProtocol.lean`）・区切りのモデル（`ChunkModel.lean`・`SliceModel.lean`）・区切りの中身の性質
（`ChunkRunLemmas.lean`・`SliceRunLemmas.lean`）・中心の繰り返し（`ChunkPLemmas.lean`）・受け渡しの段（`ChunkEachLemmas.lean`・
`SliceEachLemmas.lean`）に分け直し、39 本の定理の証明を書き直した（37 本はいちばん一般の形の系に、`%chunk_p` の中心の 2 本は
要素1つぶんの補題 `chunk_p_step` を使う形に）。前からある定理の名前と主張は変えていない（組み直す前と後の両方をビルドして、
全定数の型と定義の値を機械で比べた。道具は `scripts/statement-diff.sh` として残した）。意味論・`harness/ast.rb`・凍結した主張は
変えておらず、信頼する基盤は増えも減りもしていない。

段階77（2026-12-03、`docs/decisions/2026-12-03-array-index-delete-uniq.md`）で、意味論に Array#index・Array#delete（ブロックつきも）・
ブロックつきの Array#uniq（要素が1つ以下ならブロックを呼ばない）・配列どうしの `-` を足し、その一般の仕様（`ArrayIndexLemmas.lean`）を
証明した。意味論の定義は変わったが、正しさの根拠はこれまでどおり CRuby・Spinel との差分テスト（`tests/programs/` 全体と
`array_index_delete.rb`）で、信頼する基盤は増えも減りもしていない。`harness/ast.rb`（信頼する基盤）は、`index` とブロックつきの
`delete` を Enumerable のメソッドと同じ呼び出しとして読むように名前の一覧を足しただけで、読み方の形は変えていない。凍結した主張は変えていない。

段階76（2026-12-03、`docs/decisions/2026-12-03-hash-eq.md`・`docs/decisions/2026-12-03-chunk-err-more.md`）で、意味論の `eqH` に
`Hash#==`（別の番地の Hash どうしを組で比べる。既定値は比べない）を足し、その性質（`HashEqLemmas.lean`）と、予約された Symbol の
キーの例外の `reject`・`each_with_index`・`take_while`・`drop_while`、`chunk_while`・`slice_when` の `each_with_index`
（`ChunkErrMoreLemmas.lean`）を証明した。意味論の定義は変わったが、正しさの根拠はこれまでどおり CRuby・Spinel との差分テスト
（`tests/programs/` 全体と `hash_eq.rb`）で、信頼する基盤は増えも減りもしていない。`harness/ast.rb` と凍結した主張は変えていない。

段階75（2026-12-03、`docs/decisions/2026-12-03-array-eq.md`）で、意味論の `eqH` に `Array#==`（別の番地の配列どうしを要素で比べる）を足し、
その性質と Hash の `find_index(obj)` の一般の仕様（`ArrayEqLemmas.lean`）を証明した。意味論の定義は変わったが、正しさの根拠は
これまでどおり CRuby・Spinel との差分テスト（`tests/programs/` 全体と `array_eq.rb`）で、信頼する基盤は増えも減りもしていない。
`harness/ast.rb` と凍結した主張は変えていない。

段階74（2026-12-03、`docs/decisions/2026-12-03-chunk-key-index.md`）で、Enumerator の `each_with_index` の一般の仕様、キーつき `chunk` の
`each_with_index`・`filter_map`、予約された Symbol のキーの例外の `to_a`・`select`・`filter_map`・`partition`（`ChunkKeyIndexLemmas.lean`）を証明した。
意味論・`harness/ast.rb`・凍結した主張は変えていない。どれも**意味論の定義についての証明**で、信頼する基盤は増えも減りもしていない。

段階73（2026-12-03、`docs/decisions/2026-12-03-chunk-reserved-key.md`）で、`chunk` のキーが `_` で始まるほかの Symbol のときの
RuntimeError の一般の仕様（`ChunkReservedLemmas.lean`）を証明した。意味論・`harness/ast.rb`・凍結した主張は変えていない。
どれも**意味論の定義についての証明**で、信頼する基盤は増えも減りもしていない。

段階72（2026-12-03、`docs/decisions/2026-12-03-chunk-key-while.md`）で、キーが Symbol・nil・`:_separator`・`:_alone` の `chunk` の Enumerator の
`partition`・`drop_while`・`take_while` の一般の仕様（`ChunkKeyWhileLemmas.lean`）を証明した。意味論・`harness/ast.rb`・凍結した主張は変えていない。
どれも**意味論の定義についての証明**で、信頼する基盤は増えも減りもしていない。

段階71（2026-12-03、`docs/decisions/2026-12-03-range-hash-while.md`）で、組み込みの Range・Hash の `take_while`・`drop_while` と Range の
`find_index(obj)` の一般の仕様（`RangeHashWhileLemmas.lean`）を証明した。意味論・`harness/ast.rb`・凍結した主張は変えていない。どれも
**意味論の定義についての証明**で、信頼する基盤は増えも減りもしていない。

段階70（2026-12-03、`docs/decisions/2026-12-03-chunk-keys.md`）で、`chunk` のキーに Symbol と特別な値（nil・`:_separator`・`:_alone`）を許す一般の仕様
（`ChunkKeyLemmas.lean`）を証明した。意味論・`harness/ast.rb`・凍結した主張は変えていない。どれも**意味論の定義についての証明**で、
信頼する基盤は増えも減りもしていない。

段階69（2026-12-03、`docs/decisions/2026-12-03-chunk-take-while.md`）で、`chunk`・`chunk_while`・`slice_when` の Enumerator の `take_while` と
区切りの極大性（両どなりで切れている形）の補題（`ChunkTakeWhileLemmas.lean`）を証明した。意味論・`harness/ast.rb`・凍結した主張は変えていない。
どれも**意味論の定義についての証明**で、信頼する基盤は増えも減りもしていない。

段階68（2026-12-03、`docs/decisions/2026-12-03-drop-while.md`）で、意味論に Enumerable の `drop_while`（`include Enumerable` したクラス・
組み込みの Range と Hash・Enumerator）と、組み込みの Array の自分の `take_while`・`drop_while`（最後に配列から切り出す内部のメソッド
`%take`・`%drop`）を足し、`harness/ast.rb` の `ENUMERABLE_METHODS` に `drop_while` を足した。意味論の定義が増えただけで、どれも
CRuby・Spinel との差分テスト（`tests/programs/drop_while.rb`・`spinel_bug_array_take_while_live.rb`）で確かめている。
`ENUMERABLE_METHODS` は信頼する基盤の `harness/ast.rb` の一部なので、読み替えの対象の名前が1つ増えた（読み方は変わらない）。
一般の仕様（`DropWhileLemmas.lean`）はどれも**意味論の定義についての証明**で、凍結した主張は変えていない。

段階66（2026-12-03、`docs/decisions/2026-12-03-enumr-partition.md`）で、Enumerator の `partition`・`take_while` の一般の仕様
（`PartitionLemmas.lean`）を証明した。意味論・`harness/ast.rb`・凍結した主張は変えていない。どれも**意味論の定義についての証明**で、
信頼する基盤は増えも減りもしていない。

段階65（2026-12-03、`docs/decisions/2026-12-03-slice-map.md`）で、`chunk_while`・`slice_when` の Enumerator の `map`・`select`・`reject`・`to_a` と、
Enumerator の `filter_map` の一般の仕様（`SliceMapLemmas.lean`）を証明した。意味論・`harness/ast.rb`・凍結した主張は変えていない。
どれも**意味論の定義についての証明**で、信頼する基盤は増えも減りもしていない。

段階64（2026-12-03、`docs/decisions/2026-12-03-enumr-select.md`）で、Enumerator の `to_a`・`select`・`reject` の一般の仕様
（`EnumrSelectLemmas.lean`）と、chunk の Enumerator が渡す配列が新しい番地にあること（`runRF`）を証明した。意味論・`harness/ast.rb`・凍結した主張は
変えていない。どれも**意味論の定義についての証明**で、信頼する基盤は増えも減りもしていない。

段階63（2026-12-03、`docs/decisions/2026-12-03-chunk-map.md`）で、ブロックを覚える `chunk` の Enumerator の `map` の一般の仕様
（`ChunkMapLemmas.lean`）と、ブロックがヒープの決まった番地を書き換えてよい形 `ChunkYieldsW` を証明した。意味論・`harness/ast.rb`・凍結した主張は
変えていない。どれも**意味論の定義についての証明**で、信頼する基盤は増えも減りもしていない。

段階62（2026-12-03、`docs/decisions/2026-12-03-slice-runs-contents.md`）で、`slice_when`・`chunk_while` の区切りの中身の性質（`SliceRunLemmas.lean`）と、
それを使う `longest_ascending` の仕様を証明した。意味論・`harness/ast.rb`・凍結した主張は変えていない。どれも**意味論の定義についての証明**で、
信頼する基盤は増えも減りもしていない。

段階60（2026-12-03、`docs/decisions/2026-12-03-chunk-each.md`）で、`.to_a` をすぐにつけない `x.chunk { ... }`・`chunk_while`・`slice_when` を入れた。
**`x.chunk { |e| ... }` を、ブロックを Proc にした `x.%chunk_e(proc { |e| ... })` に読むのは `harness/ast.rb` の読み替え**で、信頼する基盤に入る
（CRuby がブロックを Proc にして覚えた Enumerator を返すことに合わせた。`.to_a` をすぐにつける形は段階48・50 の読み替えのまま）。
意味論には、内部のメソッド `%chunk_e`・`%chunk_y`・`%chunk_p` など（意味論の式で書いた本体）と、Enumerator が覚えるメソッドの名前 `%chunk_y` などを足した。
新しい評価の規則と `Expr` の構成子は足していない。外部イテレータ（`next`・`peek`）は、覚えた Proc を何度も呼ぶので意味論の対象外にした。
振る舞いが変わるのは、`.to_a` をすぐにつけない `chunk`・`chunk_while`・`slice_when` を使うプログラムだけ（それまでは `harness/ast.rb` が読まなかった）。
`ChunkEachLemmas.lean` の証明は**意味論の定義についての証明**。

段階59（2026-12-03、`docs/decisions/2026-12-03-each-with-index-enumerator.md`）で、ブロックなしの `each_with_index` の Enumerator が
`next`・`peek` の一般の仕様の前提を満たすこと（`EwiEnumLemmas.lean`）と、値を渡す `find_index(obj)` の一般の仕様（`FindIndexValLemmas.lean`）を
証明した。意味論・`harness/ast.rb`・凍結した主張は変えていない。どれも**意味論の定義についての証明**で、信頼する基盤は増えも減りもしていない。

段階58（2026-12-03、`docs/decisions/2026-12-03-all-none-find-index.md`）で、`all?`・`none?`・`find_index` の一般の仕様
（`PredIndexLemmas.lean`）を証明した。意味論・`harness/ast.rb`・凍結した主張は変えていない。どれも**意味論の定義についての証明**で、
信頼する基盤は増えも減りもしていない。

段階56（2026-12-03、`docs/decisions/2026-12-03-stop-iteration-result.md`）で、意味論の例外 `Error.exc`・`Value.exc` に3つ目の値 result（既定値 nil）を
持たせ、Enumerator の `next`・`peek` が上げる StopIteration の result（回したメソッドの戻り値）と、値を使う位置の `loop`（`%loop_v`）が
その result を返すことを入れた。凍結した `Correct.lean` の文面は既定値で今までどおり型が通り、意味も変わらない（result が nil の例外）。
新しい評価の規則と `Expr` の構成子は足していない（内部の String のメソッド `%stop_iteration` と例外の値の `result`・`%result` を `evalSendMore` に足した）。
`harness/ast.rb` は `result` を Enumerator 系の呼び出しとして読む1行を足しただけで、信頼する基盤は増えも減りもしていない。
振る舞いが変わるのは、値を使う位置の `loop` が StopIteration で終わるプログラム（それまでは意味論の対象外）と、例外の値の `result` を使うプログラムだけ。

段階55（2026-12-03、`docs/decisions/2026-12-03-enumerator-with-index.md`）で、ヒープが伸びてよい形の `next`・`peek` の一般の仕様
（`PackSeqR`）と、`with_index` で重ねた Enumerator がその前提を満たすこと（`WithIndexLemmas.lean`）を証明した。意味論・`harness/ast.rb`・凍結した主張は
変えていない。どれも**意味論の定義についての証明**で、信頼する基盤は増えも減りもしていない。

段階54（2026-12-03、`docs/decisions/2026-12-03-enumerator-int-str.md`）で、Integer・String の Enumerator（`times`・`upto`・`downto`・`each_char`）が
段階53 の一般の仕様の前提を満たすこと（`EnumPrimLemmas.lean`）と、組み込みの Array の `find`・`any?` の一般の仕様（`ArrFindLemmas.lean`）を証明した。
意味論・`harness/ast.rb`・凍結した主張は変えていない。どれも**意味論の定義についての証明**で、信頼する基盤は増えも減りもしていない。

段階53（2026-12-03、`docs/decisions/2026-12-03-enumerator-peek-range.md`）で、`next`・`peek`・`rewind` の一般の仕様を、覚えたメソッドによらない形
（`%each_pack` が渡す値の列 `PackSeq` と `%next_ok` の検査 `NextOkNil` を前提にした形）で証明し、配列と Range の Enumerator に当てはめた
（`EnumPeekLemmas.lean`）。意味論・`harness/ast.rb`・凍結した主張は変えていない。どれも**意味論の定義についての証明**で、信頼する基盤は増えも減りもしていない。

段階52（2026-12-03、`docs/decisions/2026-12-03-enumerator-next-spec.md`）で、段階51 の外部イテレータの一般の仕様を証明した
（`EnumNextLemmas.lean`）。意味論・`harness/ast.rb`・凍結した主張は変えていない。`next` が配列の `i` 番目を返して位置を進めること
（`arr_enum_next`）・最後まで回ると StopIteration（`arr_enum_next_end`）・ブロックなしの `each` が位置 0 の Enumerator を作ること（`arr_each_enumr`）・
`loop` が StopIteration で止まること（`loop_stops`）は、どれも**意味論の定義についての証明**で、意味論の手順（回し直し）が CRuby の Fiber と
同じ値になることは段階51 と同じく差分テストによる。信頼する基盤は増えも減りもしていない。

段階47（2026-12-02、`docs/decisions/2026-12-02-float-step.md`・`docs/decisions/2026-12-02-zip-minmax.md`）で、Float の `step`、`zip`・`minmax`・`minmax_by`、
ブロックの引数の入れ子の分解を入れた。Float の `step` は `blockSendO` の新しい場合（`fstepO`）で、CRuby の `ruby_float_step_size`・`ruby_float_step` を
倍精度の演算のまま写した `floatStepSize`・`floatStepAt`（意味論の定義の一部。CRuby・Spinel との一致は `harness/float_step_check.rb` の差分テストで確かめる）。
`zip`・`minmax`・`minmax_by` は段階44〜46 と同じく意味論の式で書いたメソッドの本体（Array#zip は引数を写す、Enumerable#zip は写さない、の違いを含む）。
**ブロックの引数の入れ子の分解 `|(k, v), memo|` は `harness/ast.rb` の読み替え**（その位置の引数を `%d<i>` で受け取り、本体の前に多重代入
`k, v = %d<i>` を置く）で、信頼する基盤に入る。`Expr`・`ClassDef` の構成子は増やしていない。`Correct.lean` の主張の文面と凍結した主張は変えていない
（`DenoteProof.lean` の `blockSendO_congr`・`blockSendO_eventually` に `fstepO` の場合を足した）。

段階46（2026-12-02、`docs/decisions/2026-12-02-builtin-enum.md`）で、組み込みの Array・Range・Hash の Enumerable のメソッドを入れた。
意味論は、段階44・45 の Enumerable の本体をクラス名を `Array`・`Range`・`Hash` にして使う（`builtinEnumTable`。`invokeO` がメソッド表になければここから探す）。
組み込みのメソッドが扱わない名前（`enumFallback`）だけを本体に渡す（`dispatchO`・`blockDispatchO`）。Hash の本体は内部のメソッド `%each_assoc`
（`hashAssocBlk`。組の配列を1つ渡す。Ruby からは呼べない名前）を呼ぶ。`Expr`・`ClassDef` の構成子は増やしていない。`Correct.lean` の主張の文面と
凍結した主張は変えていない（`DenoteProof.lean` に `invokeDefO`・`invokeBuiltinO`・`hashAssocBlk` の補題と、`dispatchO`・`blockDispatchO` の新しい場合を足した）。
どの名前を本体に渡すか（CRuby の Array・Range・Hash が自分で定義していて挙動が違うものを除く）は、CRuby の `instance_method(m).owner` と
差分テストで決めたもので、意味論の定義の一部（証明の外の判断）。振る舞いが変わるのは、組み込みの値でそれらの名前を呼ぶプログラムだけ
（それまでは `harness/ast.rb` が読まなかったか、意味論の対象外だった）。

段階40（2026-12-02、`docs/decisions/2026-12-02-open-class-inherit.md`）で `ClassDef` に `parent`、`HeapObj` に `cls` を足し、Integer・Float・String の値への
呼び出し（`dispatchO`）を、組み込みのメソッドの名前でなければ開いたクラスに足したメソッドを呼ぶ形（`primSendO`）にした（範囲はユーザーが承認済み）。
`Correct.lean` の主張の文面と凍結した主張は変えていない（`DenoteProof.lean` の `dispatchO_congr`・`dispatchO_eventually` に場合を足した）。
凍結していない補題 `dispatch_int`・`dispatch_str`・`dispatch_float`・`dispatchO_int`・`dispatchO_str`・`dispatch_of_noObj` に「組み込みのメソッドの名前」の前提を、
`dispatch_ref` に `%alloc` でない前提を足した（具体的な名前なら自動で示す既定の引数）。`isAM_run` の値は `isAVH st.heap` になった。`Specs/*.lean` の主張は変えていない。
振る舞いが変わるのは、組み込みのクラスを開く形・継承を使うプログラムと、意味論にない組み込みのメソッドを呼ぶプログラム（対象外のメッセージが変わるだけ）。

段階39（2026-12-02、`docs/decisions/2026-12-02-raise-rescue-defaults.md`）で `Expr` に `isA`・`raiseC`・`raiseV`・`rescue`・`ensure`、`Value` に `exc`、
`MethodDef` に `defaults`、`RescueArm` を足した（L1 の機能追加はユーザーが承認済み）。`Correct.lean` の主張の文面と凍結した主張は変えていない。
例外で呼び出しを抜けるときに呼び出した側の変数を戻すようにしたので、凍結していない補題 `table_call_error`・`table_procArg_call_error`・`table_call_home`・
`yieldBlkO_cons` の結論の状態を `excFix ...` の形に変えた（Ruby の例外 `.exc` のときだけ変数とフレームを戻す。ほかの失敗では同じ）。
`Specs/IntTimes.lean` は補題の中の関係に例外の場合を足して、主張はそのまま通した。`Specs/*.lean` の主張は変えていない。
振る舞いが変わるのは、これまで `harness/ast.rb` が読まなかった形を使うプログラムだけ（例外を捕まえないプログラムでは、抜けたあとの変数を誰も読まない）。

### 意味論の組み込みのクラスを開く形と継承（docs/decisions/2026-12-02-open-class-inherit.md）

- Integer・Float・String を開いて `def` を足せる。意味論が組み込みとして扱うメソッドの名前（`builtinMethodNames`）と Ruby が暗黙に呼ぶ名前は足せない。
  組み込みでない名前の呼び出しは、足したメソッド `Integer#f` を探す
- `class C < P`（P はファイルで前に定義したクラスか例外クラス）。メソッドはクラスを定義したときに P の表を写して探す。`super` は `P#m(self, args)` の呼び出し
- `is_a?`・`rescue` の祖先は、ヒープの印 `HeapObj.cls C P` をたどる。自前の例外クラスは本体が空のものだけ
- テストプログラム: `open_class.rb`・`inherit.rb`・`inherit_exc.rb`・`inherit_heap.rb`・`int_gcd_open.rb`

### 意味論の既定引数・is_a?・raise・rescue・ensure（docs/decisions/2026-12-02-raise-rescue-defaults.md）

- `raise "m"` は RuntimeError、`raise C` はメッセージがクラス名、`raise C, m`・`raise C.new(m)`、`raise e` は投げ直し、ほかの値は TypeError。C は組み込みの例外クラス 15 個
- `rescue` は上から、例外のクラスの祖先（`excParent`）に節のクラスが入る最初の節。クラスなしと `x rescue y` は StandardError。`ensure` は fuel 切れと意味論の対象外のほかは必ず実行する
- 例外で呼び出し・ブロック・proc を抜けるとき、呼び出した側の変数とフレームに戻す
- 既定引数は呼び出したメソッドの中で左から代入する。引数の数のエラーは `expected 1..2` の形
- `is_a?` の祖先は CRuby 4.0 の `ancestors` に合わせた
- **意味論の対象外**: Spinel モードで整数のオーバーフローの RangeError を rescue したとき、proc の `break`・`return` が LocalJumpError を捕まえる rescue を通り抜けるとき、
  String でないメッセージの `raise C, m`、例外の `inspect`（`p e`）
- テストプログラム: `default_args.rb`・`raise_rescue.rb`・`rescue_control.rb`・`rescue_class.rb`・`is_a.rb`・`raise_uncaught.rb`・`rescue_overflow.rb`（lean-out-of-model: spinel）・
  `spinel_bug_rescue_ivar.rb`（spinel-bug）、目標プログラム `int_gcd.rb`。ランダム差分テストは `harness/fuzz.rb --l1`

### 意味論の Symbol・定数・多重代入（docs/decisions/2026-12-02-symbol-const-masgn.md）

- Symbol: `==`・`!=` は名前の一致、`to_s`・`to_sym`・`inspect`・`length`・`size`、String の `to_sym`、`when :a`、Hash のキー（表示は `{a: 1}`、`=` で終わる名前は `{"c=": 1}`）。
  大小の比較は意味論の対象外、ほかの二項演算子は NoMethodError
- 定数: トップレベルの `X = e` をヒープの末尾に置き、メソッドの中からも読める。代入する前に読むと NameError。再代入は意味論の対象外
- 多重代入: 右辺を左から評価し、左辺に左から代入する。右辺が配列1つなら要素を配る。足りない左辺は nil。式の値は nil（値を使う位置は `harness/ast.rb` が読まない）
- テストプログラム: `symbol_basic.rb`・`symbol_hash.rb`・`symbol_nomethod.rb`（spinel-refuses）・`const_basic.rb`・`const_before_def.rb`・`masgn_basic.rb`、目標プログラム `light_fib.rb`。
  ランダム差分テストは `harness/fuzz.rb --l1`

### 意味論のブロックつきの upto・downto・each_char・each_slice（docs/decisions/2026-12-02-block-builtins.md）

- `n.upto(m) { |i| ... }`・`n.downto(m) { |i| ... }`: 終わり `m` は呼び出しのときに一度だけ決まる。受け手 `n` を返す（`break v` なら v）
- `s.each_char { |c| ... }`: 1文字の String を順に渡し、受け手を返す（意味論の String はいつも ASCII）
- `ary.each_slice(k) { |sl| ... }`: i 回目の直前のいまの配列の `i * k` 番目から k 個の新しい配列を渡し、受け手を返す（Ruby 3.1 から）。k が正でなければ ArgumentError `invalid slice size`
- **意味論の対象外**: Integer でない終わりの `upto`・`downto`、Range・Hash の `each_slice`、ブロックなしの呼び出し（Enumerator）
- テストプログラム: `block_builtins.rb`・`block_builtins_slice_zero.rb`・`block_builtins_slice_negative.rb`・`spinel_bug_upto_limit.rb`（spinel-bug）、目標プログラム `block_tools.rb`

### 意味論のよく使う組み込みメソッド（docs/decisions/2026-12-01-common-builtins.md）

- Integer: `even?`・`odd?`・`zero?`・`abs`（Spinel モードであふれると RangeError）・`chr`（印字できる ASCII と名前のある制御文字は1文字の String、0〜255 の外は RangeError）
- String: `reverse`・`upcase`・`downcase`（ASCII だけ）・`empty?`・`include?(String)`・`ord`（空なら ArgumentError）・`* n`（負なら ArgumentError）、
  配列を作る `split`（引数なしか `" "` は空白で、`""` は1文字ずつ、ほかは区切りの文字列で分け、末尾の空の部分を除く）・`chars`
- Array: `<<`（`push` と同じ）・`first`・`last`（空なら nil）・`empty?`・`include?`（`count(x)` と同じ比べ方）・`reverse`（新しい配列）・`join`・`join(String)`
- **意味論の対象外**: 名前のない制御文字（0〜6・14〜26・28〜31・127）と 128〜255 の `chr`（CRuby の `0.chr.inspect` は `"\x00"`、Spinel は `"\u0000"`）、
  オブジェクト（入れ子の配列など）を要素に持つ配列の `join`、Float を含む配列の `include?`、`split` の回数の上限と正規表現、結果が 2^30 文字を超える `*`、String の `<<`
- テストプログラム: `builtins_array.rb`・`builtins_string.rb`・`builtins_int.rb`・`builtins_ord_empty.rb`・`builtins_chr_range.rb`・`builtins_chr_negative.rb`・
  `builtins_abs_overflow.rb`（known-diff）・`builtins_str_mul_negative.rb`、目標プログラム `word_tools.rb`

### 意味論の p（docs/decisions/2026-12-01-p.md）

- `p(a, ...)`: 引数を左から評価し、それぞれの `inspect`（段階21 の `inspectTop?`）を1行ずつ出す。値は、引数なしなら nil、1つならその値（同じ参照）、2つ以上なら引数を並べた新しい配列（`pO`）
- **意味論の対象外**: `inspect` が定まらない値（値オブジェクト・Proc・ASCII でない文字を含む String、それらを含む配列・Hash）の `p`。何も出さずに対象外になる。`pp` は対象外のまま（`print` は段階49 で入った）
- テストプログラム: `p_basic.rb`、`p_raise.rb`、目標プログラム `p_trace.rb`。`tests/balas/p_object.rb` は `bin/balas check` が値オブジェクトの `p` を対象外として行つきで知らせることの確認

段階21（2026-12-01、`docs/decisions/2026-12-01-show-collections.md`）でも `Expr`・`HeapObj` は変えず、配列と入れ子のコレクションの表示（`puts`・式展開・`to_s`・`inspect`）を足した。
`Correct.lean` の主張の文面と凍結した主張は変えていない（`DenoteProof.lean` は変更なしで通った。`puts`・式展開・組み込みのメソッドは、評価器と翻訳が同じ関数 `putsO`・`interpO`・`arraySendO` などを呼ぶため）。
振る舞いが変わるのは、これまで `outOfModel` だったもの（下のもの）だけ。既存の補題の文面は変えていない。

### 意味論の print・format・String#%（docs/decisions/2026-12-03-format-print.md）

- `print(a, ...)`: 引数を左から評価し、それぞれの `to_s`（式展開と同じ。配列と Hash は `inspect`）を改行なしでつなげて書く。値は nil（`printO`）。`printf(fmt, ...)` は `print(format(fmt, ...))`
- `format(fmt, a, ...)`・`sprintf`・`fmt % v`（`v` が配列のリテラルなら要素を引数に）: 指示子 `%d`・`%i`・`%u`・`%x`・`%X`・`%o`・`%b`・`%f`・`%s`・`%%`、フラグ `-`・`0`・`+`・空白、幅、精度（`formatE`）。
  `%d` に Float を渡すと 0 の方へ切り捨て、nil は TypeError、引数が足りなければ ArgumentError。余った引数は使わない
- `%f` の数字は CRuby の `BSD__dtoa` のモード3（桁が 14 以下なら倍精度の近道で作り、余りが 1/2 から誤差の幅の中なら偶数に寄せる。`format("%.2f", 2.675)` は 2.68）。
  Spinel も同じ手順を写している（`sp_float_round_ruby`）
- **意味論の対象外**: `%e`・`%g`・`%c`・`%p`・`#` フラグ・`*`・`%<name>`・`%{name}`・`1$`、負の数を符号のフラグなしで `%x`・`%o`・`%b` に出す形、`%d` に文字列、
  `%f` に文字列・無限大・NaN、非正規化数を 300 桁以上で出す `%f`、`%s` にオブジェクト、`String#%` に配列の変数（リテラルでない配列）、値オブジェクトの `print`
- テストプログラム: `format_print.rb`（定理の対象）、`format_too_few.rb`、`format_nil_int.rb`。ランダムな差分テスト `harness/format_check.rb`（`make check` は固定シードの 600 行。
  作ったときにシード 1〜26 の 4 万行以上で一致を確かめた）

### 意味論の配列と入れ子のコレクションの表示（docs/decisions/2026-12-01-show-collections.md）

- 配列の `to_s`・`inspect`・式展開: `[e1, e2]`（`inspectV?`）。要素の配列・Hash も入れ子で表示し、表示している途中の配列・Hash がまた出てきたら `[...]`・`{...}`（CRuby の `rb_exec_recursive`）。
  Hash の `to_s`・`inspect`・`puts`・式展開も、値に配列・Hash を持てるようになった
- 配列の `puts`: 要素ごとに1行（入れ子の配列は平らにする。空の配列は何も出さない。`nil` は空の行。Hash の要素は `inspect` の1行。自分を含む配列は `[...]` の1行。`putsLinesV?`）
- Integer・Float・String・nil・true・false・Range の `inspect` と、nil・true・false・String・Range の `to_s`
- **意味論の対象外**: 値オブジェクト・Proc を要素に持つ配列・Hash の表示（CRuby はアドレスを含む）、ASCII でない文字を含む String の `inspect`、`p`・`print`・`pp`（`p` は段階29 で足した）
- テストプログラム: `show_basic.rb`、`show_recursive.rb`、Spinel のバグの再現 `spinel_bug_puts_recursive_array.rb`（`# spinel-bug:`）と目標プログラム `show_table.rb`

段階20（2026-12-01、`docs/decisions/2026-12-01-each-with-index.md`）でも `Expr`・`HeapObj` は変えず、組み込みのメソッドと、`puts`・式展開の Hash の表示を足した。
`Correct.lean` の主張の文面と凍結した主張は変えていない（`DenoteProof.lean` の `blockSendO_congr` / `_eventually` の場合分けに1行ずつ足した）。
振る舞いが変わるのは、これまで `outOfModel` だったもの（下のもの）だけ。既存の補題の文面は変えていない。

### 意味論の each_with_index・Hash の表示・Float の sum（docs/decisions/2026-12-01-each-with-index.md）

- 配列・Range の `each_with_index { |x, i| ... }`: 要素と添字の2つをブロックに渡し、レシーバを返す（`eachIdxO`。配列は `each` と同じく毎回いまの長さを読む）。`break`・`next`・`return` はほかのブロックと同じ
- Hash の `puts h`・`"#{h}"`・`h.to_s`: `{k => v, ...}`（CRuby 3.4 からの形。段階20 の `hashInspect?` は段階21 で入れ子も表示する `inspectV?` に置き換えた）。値は Integer・true・false・nil・String・Float・Range だけ。String の `inspect` は ASCII だけ（`"`・`\`・`#{`・`#$`・`#@` の前に `\`、名前のある制御文字は `\n` など、ほかの制御文字は `\u00XX`）
- Float を含む `sum`: Integer を正確に足した後、最初の Float から先を Kahan-Babuska の補正つきで足す（`kbStep`・`kbLoop`。CRuby の `rb_ary_sum` と `sum_iter_Kahan_Babuska`）。
  初期値が Float の `Array#sum(0.0)` は CRuby では補正なしの `+`（`plainFloatSum`）、Range・Hash の `sum(0.0) { }` は補正つき
- **意味論の対象外**: 引数が1つのブロックの `each_with_index`、Hash の `each_with_index`、`each.with_index` などの Enumerator、
  配列・Hash・値オブジェクトを値に持つ Hash の表示、ASCII でない文字を含む String の表示（CRuby ではロケールで変わる）、配列の `puts`、
  Spinel モードの `Array#sum(0.0)`（`spinel-array-sum-float-init`）、ブロックなしの `Range#sum(0.0)`、Integer と Float 以外を含む `sum`
- テストプログラム: `each_with_index.rb`、`each_with_index_error.rb`、`hash_puts.rb`、`float_sum.rb`、`float_sum_init.rb`（`known-diff`）、`float_sum_overflow.rb`（`known-diff`）と目標プログラム `index_stats.rb`

### 意味論の count・min・max・sort・inject（docs/decisions/2026-12-01-count-sort-inject.md）

- 配列: `count`・`count(x)`・`count { }`・`min`・`max`・`sort`（`min`・`max`・`sort` は要素がすべて Integer のとき）・`inject`・`reduce`（初期値あり・なし）。
  Range: `count`・`count { }`・`min`・`max`・`inject`・`reduce`。Hash: `count`・`count { |k, v| }`
- `count(x)` は要素ごとに `e == x` を左から評価する。`inject` は CRuby の `inject_i` と同じく途中の値を持ち、空で初期値がなければ nil。`sort` は挿入ソート
- **意味論の対象外**: Integer 以外を含む配列の `min`・`max`・`sort`、ブロックつきの `sort`・`min`・`max` と `sort_by` など、`count(x)` の Float の比較、
  Hash の `inject`・`min`・`max`・`sort`、Symbol の `inject(:+)`、引数が1つのブロックの `inject`、Spinel モードで int64 に収まらない `Range#count`
- テストプログラム: `enum_fold.rb`、`enum_fold_ctl.rb`、`enum_fold_errors.rb` と目標プログラム `fold_stats.rb`、Spinel のバグの再現 `empty_range_inject.rb`（`# spinel-bug:`）

### 意味論の map・select・reject・sum（docs/decisions/2026-12-01-map-select-sum.md）

- 配列・Range: `select`・`filter`・`reject`・`sum`・`sum(s)`（ブロックあり・なし）。Hash: `map`・`select`・`filter`・`reject`（既定値 nil の新しい Hash）・`sum { |k, v| }`・`sum(s) { |k, v| }`
- `sum` は Integer だけを左から1つずつ足す（Spinel モードは途中のあふれで RangeError）。ブロックつきの `sum` が Spinel モードであふれる場合と、`Range#sum` が Spinel モードであふれる・要素が 2^30 個を超える場合は意味論の対象外
- 配列の `select` はブロックの後の要素を、`reject` はブロックに渡した要素を残す。Hash の `select`・`reject` は Hash の写しを回す。Hash の `map`・`sum` は `each` と同じく回している間の新しいキーで RuntimeError
- **意味論の対象外**: Float・String・nil の `sum`、ブロックなしの Hash の `sum`、`count`・`min`・`max`・`sort` など、配列の要素を分解するブロックの引数
- テストプログラム: `enum_basic.rb`、`enum_mutation.rb`、`sum_overflow.rb`、`sum_block_overflow.rb`、`range_sum_overflow.rb` と目標プログラム `enum_stats.rb`、
  Spinel のバグの再現 `enum_capture_spinel.rb`・`hash_map_add_key.rb`・`range_sum_huge.rb`・`hash_fetch_default_lazy.rb`・`empty_hash_literal_key.rb`（`# spinel-bug:`）

### 意味論の Range・範囲のパターン・until（docs/decisions/2026-12-01-range-until.md）

- Range は両端が Integer のものだけ（`Value.range`。ヒープに置かない不変の値）。`include?`・`member?`・`cover?`・`===`・`first`・`last`・`each`・`map`、`puts` と式展開（`1..5`）、`==`（両端と `...` かどうかで比べる）
- `include?` などに Float を渡すと正確に比べ、数でない値は false（CRuby と Spinel で確認）。ユーザー定義のクラスのオブジェクトは意味論の対象外
- `case` のパターンに Integer のリテラルを両端にした範囲（`pat === v` は `cover?`）
- `until c ... end`・`b until c` は `harness/ast.rb` が `while !c` に読み替える（下の信頼する基盤を参照）。修飾子の if・unless・while は段階1から Prism が同じノードにするので読めていた
- テストプログラム: `range_basic.rb`、`range_cover.rb`、`range_int64_edge.rb`、`case_range.rb`、`case_range_big_pattern.rb`、`until_modifier.rb` と目標プログラム `grades.rb`。
  ランダム差分テストも範囲のパターン・`(lo..hi).include?(e)`・両端が式の `(a..b).each` を作る

### 意味論の return（docs/decisions/2026-12-01-return.md）

- メソッドの本体（トップレベルのメソッドとクラスのインスタンスメソッド。ブロックを受け取るメソッド自身の本体を含む）の `return` / `return e`。
  if・case・while・until・組み込みのブロック（`each`・`map`・`times`、Range の `each`・`map`）の中からも、いまのメソッドを抜ける。lambda の本体の `return` は lambda の値
- **意味論の対象外**: `yield` で呼ばれるブロックの中の `return`（Ruby ではブロックを書いたメソッドから戻る）と、proc の本体の `return`（評価器の `noRetO`）
- **読まないもの**（`harness/ast.rb` が `Unsupported`）: トップレベルの `return`（CRuby ではプログラムを終える）、`initialize` の中の `return`（`new` の値は変わらない）、値が2つ以上の `return`
- **CRuby と Spinel で一致を確かめたこと**（2026-12-01）: 上の形すべてと、`yield` で呼ばれるブロックの `return`・トップレベルの `return`・`initialize` の `return`（読まない形も含む）
- テストプログラム: `return_basic.rb`、`return_overflow.rb`（`known-diff`）と目標プログラム `early_return.rb`。ランダム差分テストもメソッドの本体に `return (e) if c` を作る

### 既知の差分・意味論の対象外（注釈つきで分類）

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
| `# spinel-refuses: <理由>` | CRuby では動くが Spinel がコンパイルしない（Spinel の制約で BalasRuby の外）。Spinel が `SpinelCompileError` になることを期待し、CRuby と Lean(cruby) の一致を確かめる（コンパイルできるようになったら STALE） | `yield_recursive.rb`（ブロックを使って再帰するメソッド）, `case_range_big_pattern.rb`（int64 の外を端にした Range。Spinel は Range の両端を int64 で持つ） |
| `# spinel-bug: <reports/ の下書き>` | 見つけた Spinel のバグの回帰用。Spinel が Lean(spinel) とも CRuby とも違うことを期待する（直ったら STALE） | `spinel_bug_call_arg_order.rb`, `spinel_bug_const_divisor.rb`, `spinel_bug_empty_interp.rb`（空の式展開でコンパイラが異常終了）, `spinel_bug_times_receiver.rb`（`n.times` のブロックで n を書き換えると回数が変わる）, `spinel_bug_blockless_yield.rb`（ブロックなしでしか呼ばないメソッドの `yield` の値の型が決まらず、C がコンパイルできない）, `spinel_bug_yield_args_skipped.rb`（ブロックなしで呼ばれたメソッドの `yield(e)` が e を評価しない）, `float_round_neg_zero.rb`（桁数がリテラルの `round(n)` が `-0.0` を `0.0` にする）, `float_round_poly.rb`（poly の `round(n)` が CRuby の補正をしない）, `yield_block_return_nilable.rb`（nil になりうる値を yield するメソッドに `return` するブロックを渡すと C がコンパイルできない）, `proc_arg_yield_poly.rb`（proc を引数に渡すメソッドの `yield` の型）, `hash_fetch_nilable_default.rb`（値が nil になりうる Hash の、nil になりうる既定値の `fetch` で C がコンパイルできない）, `enum_capture_spinel.rb`（配列の `reject` と Hash の `select`・`reject` がブロックの後の値を使う）, `hash_map_add_key.rb`（Hash の `map` で新しいキーを足しても RuntimeError にならない）, `range_sum_huge.rb`（要素が 2^30 個を超える `Range#sum`）, `hash_fetch_default_lazy.rb`（キーがあると `fetch` の既定値の例外が出ない）, `empty_hash_literal_key.rb`（空の `{}` のキーが String になりコンパイルを断る）, `empty_range_inject.rb`（空の Range の初期値なしの `inject` が始点を返す）, `spinel_bug_find_index_array_miss.rb`（配列を値に渡した `find_index` が見つからないと TypeError） |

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
ブロックつきの呼び出しに読み替えること（`to_a` のない形と、ブロックの直下の `break`・`return` を読まない判定を含む）も含む。段階47から、`zip`・`minmax`・`minmax_by` をその名前に足したことと、**ブロックの引数の入れ子の分解 `|(k, v), memo|` を、その位置の引数を `%d<i>` で受け取って本体の前に多重代入 `k, v = %d<i>` を置く形に読み替えること**（入れ子の中の入れ子・`*`・proc の引数の分解を読まない判定を含む）も含む。段階45から、Enumerable の `min_by`・`max_by`・`sort_by`・`group_by`・`tally`・`uniq`・`to_h`・`each_slice`・`each_cons`・`flat_map`・`collect_concat`・`reverse_each` をレシーバつきで呼べる名前にすること、`each_with_object`・`step` のブロックつきの呼び出しと引数を読むことも含む。段階33から、ファイルの中で `def` していないメソッドをレシーバなしで呼ぶ形（`format(...)`・`rand`・定義していない `foo`）を読まない判定も含む。それまでは読んで意味論が NoMethodError にしていたが、CRuby では Kernel のメソッドが動くか NameError になり食い違っていた。段階49から、レシーバなしの `print(...)` を `Expr.printOut` に、`format(fmt, ...)`・`sprintf(fmt, ...)` を `fmt.%format(...)` に、`printf(fmt, ...)` を `print(fmt.%format(...))` に、**文字列のリテラル `% 配列のリテラル` を `%format` の呼び出しに読むこと**（同じ名前のメソッドをファイルで定義していれば読み替えない判定と、引数なしの形を読まない判定を含む）も含む）、`SpinelRun.decodeProgram`（JSON → AST）、 段階50から、`x.chunk { ... }.to_a` を内部のメソッド `x.%chunk { ... }` のブロックつきの呼び出しに読み替えること（段階48 と同じ判定）、ブロックなしの `each`・`times`・`upto`・`downto`・`each_char`・`with_index` とブロックつきの `with_index(offset)` を組み込みのメソッドの呼び出しとして読むこと、`Enumerator.new` を読まない判定、`is_a?(Enumerator)` を読むことも含む。段階51から、レシーバつきの `next`・`peek`・`rewind` を読むこと、レシーバなしのブロックつきの `loop`（同じ名前のメソッドを定義していないとき）を、値を使わない位置なら内部のメソッド `%loop`、値を使う位置なら `%loop_v` のブロックつきの呼び出しに読み替えることも含む。段階60から、`.to_a` をすぐにつけない `x.chunk { |e| ... }`・`chunk_while`・`slice_when`（引数なし・ブロックリテラル・`&.` でない・同じ名前のメソッドをファイルで定義していない）を、ブロックを Proc にした `x.%chunk_e(proc { |e| ... })` などに読み替えること（ブロックの中の `return`・`break` を読まない判定を含む）も含む。2026-12-04 から、**レシーバなしの呼び出しの行き先を Ruby と食い違わせないための判定**（docs/decisions/2026-12-04-receiverless-calls.md）も含む: トップレベルの `def` の名前が、Object・Kernel・main がすでに持つ名前（生成物 `harness/core_methods.rb` の `CoreMethods::OBJECT`）でも、Ruby が値に暗黙に問い合わせる名前やキーワード（`TOP_RESERVED`）でもなく、メソッド名の形であること。`block_given?`・`proc`・`lambda` をクラス・モジュール・Struct・Data のメンバーに定義させないこと。self が main でないかもしれないところ（クラス・モジュールの本体、Struct.new・Data.define のブロック、そこからレシーバなしで呼ばれうるトップレベルのメソッド）では、レシーバなしの呼び出しをトップレベルのメソッドの呼び出しや Kernel の組み込み（`puts`・`p`・`print`・`format`・`sprintf`・`printf`・`raise`・`loop`・`block_given?`・`proc`・`lambda`）として読む前に、self のクラスが同じ名前の自前のメソッドを持ちうるか（このファイルのクラス・モジュールのメンバーと、`CoreMethods::SELF_CLASSES`）を確かめ、持ちうるなら読まないこと。これまでは確かめておらず、CRuby と意味論で行き先が食い違う形（トップレベルの `def puts`・`def to_ary`、Struct の本体から呼ぶトップレベルの `sum` など 21 通りを実測）を読んでいた。それに伴い、段階39・49・51 の「同じ名前のメソッドをファイルで定義していれば読み替えない」のうち、トップレベルに `print`・`format`・`sprintf`・`printf`・`raise`・`loop` を定義し直す形は読まなくなった（クラスのメンバーとモジュールの関数に定義する形は、これまでどおり読む）。規則が頼る表は `make check` の `tables-check` が CRuby・意味論と照合する（上の「テスト済み」）が、「暗黙に問い合わせる名前」は実測の範囲の外では手の一覧のままで、トップレベルの def の名前の検査は読み手だけにある（意味論の `runTop` にはない）。
  `spinel-sem lean-src`（AST → `lean/SpinelSem/FromRuby/*.lean` のソース）。
  `fib_rb_*` / `gcd_rb_*` / `Balas.*_rb` の定理は「生成した Lean の AST」についての定理なので、ここが間違うと別のプログラムについて述べていることになる。
  サブセット外の構文は `Unsupported` にするが、変換そのものの正しさは差分テスト（同じ JSON の読み込みを通した AST を CRuby / Spinel と突き合わせる）
  でしか確かめていない。生成物がいまの Ruby ファイルと一致することは `make check`（`ruby-lean`）が毎回確かめる
- **`spinel-sem`（`lean/SpinelRun.lean`）**: JSON の読み込みと、Lean コンパイラでコンパイルした評価器。
  差分テストで動くのはカーネルで検査した定義ではなくコンパイル結果なので、Lean コンパイラも信頼している
  （テストの根拠についてだけ。証明は `#eval` / コンパイラに依存しない）。
  2026-12-04 に足した `spinel-sem tables`（意味論の定義にある名前の表 `reservedMethodNames`・`builtinClassNames`・`structGenNames`・
  `openableClasses` と `builtinMethodNames`・`primEnumrNames`、名前の候補のうち `isExcClass` が例外クラスとするものを JSON で出す）は、
  `tables-check` が `harness/ast.rb` の表と照合するためだけに使う
- **`bin/balas`（段階22）**: BalasRuby のコマンド。`harness/ast.rb`・`spinel-sem lean-src` を呼んで `harness/targets.txt`・`FromRuby/*.lean` を作るほか、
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
  （`sorry` は `scripts/check-proofs.sh` と `bin/balas specs` が止める）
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
  段階33 で足した `harness/balas_hints.rb`（読めないところの説明と書き換えの案、予約した名前のメンバーの指摘。予約した名前は `Eval.lean` から読む）と
  `harness/balas_survey.rb`（ふつうの Ruby のプログラムがどれだけ通るかの調査）も、利用者に知らせるだけで、定理にも差分テストの判定にも使わない。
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
