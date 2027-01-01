# 信頼の境界

[English](trust-boundary.en.md) | 日本語

何が「証明済み」で、何が「テスト済み」で、何が「信頼する基盤」（TCB。定理の前提条件とは別のもの）かをまとめた一覧。信頼する基盤が増減したら更新する。

このファイルには主要な定理・テスト方法・信頼する基盤をまとめ、長い一覧は `docs/trust-boundary/` に分割した（2026-12-04）。

| ファイル | 中身 |
| --- | --- |
| [trust-boundary/lemmas.md](trust-boundary/lemmas.md) | 段階ごとの補題と、Ruby ファイルごとの仕様定理（`Specs/`）の一覧 |
| [trust-boundary/statement-history.md](trust-boundary/statement-history.md) | 段階ごとに意味論の定義を広げた際、凍結した主張と既存補題の文面がどう変わったか（あるいは変えていないか）の記録 |
| [trust-boundary/semantics.md](trust-boundary/semantics.md) | 段階ごとの意味論の範囲・意味論の対象外・テストプログラム |
| [trust-boundary/ast-history.md](trust-boundary/ast-history.md) | `harness/ast.rb` の段階ごとの読み替えと判定（段階115まで） |
| [trust-boundary/source-rewrite.md](trust-boundary/source-rewrite.md) | 読む前の文面の書き換え（`harness/source_rewrite.rb`）の範囲と検査。2026-12-24 まで |
| [trust-boundary/changes/](trust-boundary/changes/) | 段階116からの変更ごとの記録（補題と定理・主張の変更・意味論の範囲・信頼する基盤）。上の4つは段階115で閉じた |

## 証明済み

`lean/SpinelSem/` 内にある全ファイルのすべての定数が対象。許可する axiom は `propext` / `Classical.choice` / `Quot.sound` のみ。
`scripts/AxiomAudit.lean`（`make check` の `proofs`）が、`lean/SpinelSem/` の全ファイルに含まれるすべての定数について、依存する公理がこの3つだけであること、`axiom`・`@[implemented_by]`・`@[extern]`・`unsafe` がないこと、`opaque`（`partial def` を含む）が証明の外の表示用途だけであることを確かめる（docs/decisions/2026-12-04-axiom-audit.md）。
手動で並べていた定理一覧（`lean/Checks.lean` の `#print axioms`）は 2026-12-04 に廃止した。一覧が担っていた「主要定理が欠けると気づく」役割は、同じ検査で「凍結した主張（`Correct.lean` の引数なしの `Prop`）ごとに、それを型に持つ定理が存在する」ことを確かめる仕組みへ引き継いだ（docs/decisions/2026-12-04-remove-checks-lean.md）。

### 基本の性質

| 定理 | 内容 |
| --- | --- |
| `IntMode.check_spinel_eq_cruby` | int64 に収まる値なら、Spinel モードでの演算結果の検査は CRuby モードと同じ |
| `evalLit_spinel_eq_cruby` | int64 に収まるリテラルなら、両モードで同じ値になる |
| `IntMode.check_cruby` | CRuby モードの検査は失敗しない |
| `Value.truthy_eq_false_iff` | 偽になる値は false と nil だけ |

### DSL の例

| 定理 | 内容 |
| --- | --- |
| `Examples.fact_wf` / `fibAcc_wf` / `altSquares_wf` | DSL の例が整形式である（`decide +kernel`） |
| `Examples.fact_denote` | DSL で書いた階乗のモデルが素朴な階乗と一致する |

### RecFn のコード生成（主要定理、凍結）

| 定理 | 内容 |
| --- | --- |
| **`codegen_correct_cruby : CodegenCorrectCRuby`** | 主要定理。整形式の `RecFn` から生成したプログラムを CRuby モードで評価すると、十分な fuel でモデルの値を1行出力して正常終了する |
| **`codegen_correct_spinel : CodegenCorrectSpinel`** | 主要定理。入力と途中の値がすべて int64 に収まる（`InRange`）なら、Spinel モードでも同じ結果になる |
| `RecFn.eval_body` / `RecFn.runProgram_correct` / `IExpr.eval_toExpr` ほか | 上の証明の部品（`CodegenLemmas.lean`、`CodegenProof.lean`） |
| **`codegen_correct : CodegenCorrect`** | 統一版の主要定理（`RecFn`、モードを引数にした形）。モード `m` の範囲制限に収まる（`RecFn.InRangeIn`。CRuby は常に真、Spinel は Ruby と同じ順で評価して途中の値が int64 に収まる `InRangeLazy`）なら、`m` で評価するとモデルの値を出力して正常終了する。上の2本はこの系（`InRange → InRangeLazy`） |
| **`codegen_exact : CodegenExact`** | 統一版の境界定理（`RecFn`）。入力と本体のリテラルが int64 に収まるとき、制限に収まるならモデルの値を出力し、収まらないなら出力なしの `RangeError` で止まる |
| `RecFn.denoteL_cruby` / `inRangeLazy_of_inRange` / `eval_bodyL` / `raise_body` / `IExpr.evalL_toExpr` / `IExpr.raiseL_toExpr` ほか | 上の証明の部品（`RecLazy.lean`） |
| `Examples.lazyRec_strict` / `lazyRec_codegen_spinel` | 正格版の `InRange` が必要条件でない例（使われない再帰の引数だけがオーバーフローする）。`InRange` は偽、`InRangeLazy` は真で、生成した `lazy_rec(1, 2**40)` は Spinel モードで 1 を出力する |

### GenFn のコード生成（主要定理、凍結）

| 定理 | 内容 |
| --- | --- |
| **`gen_codegen_correct_cruby : GenCodegenCorrectCRuby`** | 主要定理（一般再帰 `GenFn`）。モデルが値 v を持つ（`Denotes`）なら、生成したプログラムを CRuby モードで評価すると v を1行出力して正常終了する |
| **`gen_codegen_correct_spinel : GenCodegenCorrectSpinel`** | 主要定理。入力と途中の値がすべて int64 に収まる（`GenFn.InRange`）なら、Spinel モードでも同じ結果になる |
| `GenFn.eval_body` / `GenFn.runProgram_correct` / `GExpr.eval_toExpr` / `GenFn.denoteM_mono` ほか | 上の証明の部品（`GenProof.lean`） |
| `Examples.fib_denotes` | GenFn で書いた2回再帰の fib のモデルが、どんな n でも素朴な `fibSpec n` の値を持つ |
| `Examples.fib_codegen_cruby` / `fib_codegen_spinel` | 生成した fib は CRuby モードでどんな n でも、Spinel モードで n ≤ 92 なら `fibSpec n` を出力する |
| `Examples.gcd_denotes` / `gcd_codegen_cruby` / `gcd_codegen_spinel` | GenFn で書いたユークリッドの互除法（`/ %` を使う一般再帰）。非負の a, b でモデルは `Nat.gcd a b` になり、生成した gcd は CRuby モードで、int64 に収まれば Spinel モードでもそれを出力する |
| **`gen_codegen_correct : GenCodegenCorrect`** | 統一版の主要定理（`GenFn`、モードを引数にした形）。`Denotes` かつモード `m` の範囲制限に収まる（`InRangeIn`。CRuby は常に真、Spinel は `InRange`）なら、`m` で評価すると v を出力して正常終了する。上の `gen_codegen_correct_cruby` / `_spinel` はこの系 |
| **`gen_codegen_exact : GenCodegenExact`** | 統一版の境界定理。入力と本体のリテラルが int64 に収まるとき、制限に収まるなら v を出力し、収まらないなら出力なしの `RangeError` で止まる。CRuby は常に前者、Spinel は `InRange` で分かれる（モデル上の性質） |
| **`gen_codegen_range_error_spinel : GenCodegenRangeErrorSpinel`** | 範囲外の定理。CRuby モードのモデルが値を持つのに途中の値が int64 に収まらない（`InRange` でない）なら、入力と本体のリテラルが int64 に収まる限り、Spinel モードでは何も出力せず `RangeError` で止まる |
| `GExpr.raise_toExpr` / `GenFn.raise_body` / `GenFn.runProgram_raises` / `GenFn.denoteChecked_inInt64` ほか | 上の証明の部品（`GenRangeError.lean`） |
| `Examples.fib_not_inRange` / `fib_codegen_spinel_overflow` | 93 ≤ n なら fib は InRange でなく、生成した fib は Spinel モードで出力なしの RangeError で止まる（`fibSpec 93` はカーネルで計算） |
| `Examples.fib_wf` / `ack_wf` / `pow2_wf` / `gcd_wf` / `digits_wf` | GenFn の例が整形式である（`decide +kernel`） |

### 持ち上げ（主要定理、凍結）

| 定理 | 内容 |
| --- | --- |
| **`lift_method_correct : LiftMethodCorrect`** | 持ち上げの定理（段階0）。Ruby のメソッド定義 `d` が `GenFn` に持ち上がる（`liftMethod d = some f`）なら、`def d ...; puts d(xs)` をモード `m` で評価すると、`Denotes` と `InRangeIn` のもとでモデルの値を出力して正常終了する |
| **`lift_program_correct : LiftProgramCorrect`** | 持ち上げの定理（プログラム全体）。`liftProgram p = some (f, calls)` なら、`p` は呼び出しごとのモデルの値を順に出力して正常終了する |
| `liftExpr_sound` / `liftMethod_sound` / `liftProgram_sound` | 持ち上げた結果を生成し直すと、元の AST と正確に一致する（`f.codegen = d`）。持ち上げた関数は整形式 |
| `GenFn.call_evals` / `GenFn.runTop_calls` / `GenFn.programMany_correct` | `def f ...` に続く `puts f(...)` の列はモデルの値を順に出力する（`LiftProof.lean`） |
| `FromRuby.fib_lift` / `gcd_lift`（と `_program`） | `tests/programs/fib.rb` / `gcd.rb` から生成した AST は、`Examples.fib` / `Examples.gcd` にちょうど持ち上がる（`rfl`、カーネルで計算） |
| **`FromRuby.fib_rb_cruby` / `fib_rb_spinel` / `fib_rb_spinel_overflow`** | fib.rb の `fib` は、CRuby モードでどんな n でも、Spinel モードで n ≤ 92 なら `fibSpec n` を出力し、93 ≤ n なら出力なしの RangeError で止まる |
| **`FromRuby.gcd_rb_cruby` / `gcd_rb_spinel`** | gcd.rb の `gcd` は、非負の a, b（Spinel モードでは int64 に収まる値）で `Nat.gcd a b` を出力する |
| **`FromRuby.fib_rb_program` / `gcd_rb_program`** | fib.rb / gcd.rb をそのまま実行すると、どちらのモードでも `6765` / `6`・`21` を出力して正常終了する |

### 翻訳の定理（主要定理、凍結）と仕様の証明の土台

| 定理 | 内容 |
| --- | --- |
| **`denote_correct_thm : DenoteCorrect`** | 新しい土台の一般定理（段階1、`DenoteProof.lean`）。fuel 切れでない結果 `r` について、「十分大きな fuel の評価器 `eval` の結果が `r`」⇔「十分大きな呼び出し深さ・while 上限で、翻訳 `denote (table ms k) e` の結果が `r`」 |
| **`runDenote_correct_thm : RunDenoteCorrect`** | 上と同じ関係をプログラム全体（`runProgram` と `runDenote`）で表した形。Spinel の Bignum 昇格の後処理（`spinelPromotion`）も両側で同じ |
| `eval_mono` / `denote_of_eval` / `eval_of_denote` / `runDenote_correct` ほか | 上の証明の部品（`DenoteProof.lean`）。`RubyM` のモナド則（`RubyM.lean`） |
| `runProgram_of_noWhile` / `GenFn.program_noWhile` ほか | `while` を含まないプログラムでは `runProgram` の後処理は何もしない。DSL から生成したプログラムは `while` を含まない（`NoWhile.lean`）ため、凍結済みの主張の意味は変わらない |
| `FromRuby.*.Code.«m_eq»` | 生成された読める形の Lean コード（do 記法）は、翻訳 `denote call «m».body` とちょうど同じ（生成物内で `simp` で証明） |
| `whileM_inv_eq` / `table_call_pure` / `callsProgram_correct` ほか | 仕様を証明するための補題（`RubyMLemmas.lean`）。while の不変条件、メソッド呼び出し、`def` と `puts` の列からなるプログラム |
| **`Specs.Fib.fib_rb_cruby` / `fib_rb_spinel` / `fib_rb_spinel_overflow` / `fib_rb_program` / `Specs.Gcd.gcd_rb_cruby` / `gcd_rb_spinel` / `gcd_rb_program`** | 段階0の同名7本を、持ち上げ（`GenFn`）を使わず新しい土台から証明したもの。主張（型）が段階0と完全に同じであることを `rfl` で確かめている |
| **`Specs.Prime.prime_rb` / `prime_rb_program`** | prime.rb の `prime?(n)` は、CRuby モードでどんな n でも、Spinel モードで n ≤ 2^62 なら「n が素数か」（`IsPrime`、Mathlib なしで定義）を出力する。while の不変条件で証明 |
| **`Specs.Collatz.collatz_rb` / `collatz_rb_program`** | collatz.rb の `collatz(n)` は、`CollatzSteps B n K`（n から 1 まで K 手、途中の値は B 以下）なら K を出力する（Spinel モードでは `3B + 1` と K が int64 に収まる前提）。停止性は前提に置く |
| **`Specs.EvenOdd.even_rb` / `evenOdd_rb_program`** | even_odd.rb の相互再帰 `even?` / `odd?`。int64 に収まる非負の n で `even?(n)` は「n が偶数か」を出力する |

段階ごとの補題と、Ruby ファイルごとの仕様定理は [trust-boundary/lemmas.md](trust-boundary/lemmas.md)。
主張の由来と段階ごとの変更記録は [trust-boundary/statement-history.md](trust-boundary/statement-history.md)。

定理が言っていないことは、意味論（`Eval.lean`）が CRuby / Spinel の実際の挙動と一致すること（差分テストで確かめる）、AST → Ruby ソースの文字列化が正しいこと（Prism の再パースで確かめる）、範囲外の入力で Spinel が RangeError になること（`GenCodegenExact` / `CodegenExact` で示した）、`Thread` を使うファイルがどの順に切り替わっても同じ結果になること（文面の判定とランダムな検査で支える。下の「信頼する基盤」）の4点。

## テスト済み

| 対象 | 方法 |
| --- | --- |
| Lean の意味論（CRuby モード）と CRuby の一致 | `harness/compare.rb` が `tests/programs/*.rb` を Prism で JSON に変換し、`spinel-sem cruby` と CRuby で実行して比較 |
| Lean の意味論（Spinel モード）と Spinel の一致 | 同じく `spinel-sem spinel` と Spinel バイナリで比較 |
| CRuby と Spinel の挙動の一致 | 同じテストプログラム集を両方で実行して比較 |
| AST → Ruby ソースの文字列化（`lean/SpinelSem/Print.lean`） | `harness/gen_check.rb` が生成ソースを Prism で再パースし、Lean が生成した AST と一致するか検査 |
| DSL から生成したコードの振る舞い | `harness/gen_check.rb` がモデルの値・Lean(cruby/spinel)・CRuby・Spinel を比較。int64 に収まる例ではすべて一致する。境界定理（`CodegenExact` / `GenCodegenExact`）の前提を満たす範囲外の例では、Spinel と Lean(spinel) がともに出力なしの RangeError になることも確かめる。対象は RecFn の fact・fib_acc・alt_squares・lazy_rec（範囲は `InRangeLazy` で判定）に加え、GenFn の fib・ack・pow2・gcd・digits |
| Float（リテラルの丸め・四則演算・比較・変換・`to_s`） | `harness/float_check.rb` がランダムな倍精度の値と演算を並べたプログラムを CRuby・Spinel・Lean(cruby)・Lean(spinel) で実行して比較（`make check` では 1,200 行の `float-check`。2026-11-30 に 30,000 行で全一致）。段階9からは `%` と `round(n)` も生成し、負の桁数の `round` は CRuby と Lean(cruby) だけで比較（2026-11-30 に 10 万行あまりで全一致）。段階13からは `floor(n)` / `ceil(n)` も生成（負の桁数は CRuby と Lean(cruby) のみ。2026-12-01 に 3 万行あまりで全一致）。段階15からは 15 桁以上の `round(n)` も CRuby と Lean(cruby) だけで比較（2026-12-01 にランダム 12,161 件と float-check の 4,500 行で全一致）。Spinel モードの 12〜24 桁の `round`・`floor`・`ceil` は `numeric-method-check` が Spinel と比較 |
| 実証「to_s と to_i の往復」の Ruby 版と組み込みの一致 | `harness/int_base_check.rb` がランダムな整数・基数・文字列で `int_to_s`・`str_to_i`・`roundtrip` を呼ぶプログラムを CRuby・Spinel・Lean(cruby)・Lean(spinel) で実行して比較し、同じ値で Ruby 版と組み込みの `Integer#to_s(base)`・`String#to_i(base)` が一致するかを CRuby と Spinel で確かめる（意味論は `to_s(base)`・`to_i(base)` を持たない。接頭辞 0x・0b・0o・0d の文字列は除く）。`make check` では固定シードの 300 組（`int-base-check`）。2026-12-02 にシード 2・3 の各 2,000 組で全一致 |
| 実証「Integer#times の裏づけ」の Ruby 版と組み込みの一致 | `harness/int_times_check.rb` がランダムなレシーバとブロック本体（出力・`next`・`break`・ブロック内の `return`・レシーバ変数の書き換え）で `int_times` を CRuby・Spinel・Lean(cruby)・Lean(spinel) で実行して比較し、同じブロックに対する組み込みの `times` が CRuby と意味論で同じ出力になることを確かめる。例外で止まるブロックは 1 つずつ別プログラムにする。Spinel の組み込み `times` とは、レシーバを書き換えないブロックだけで比較する（書き換えると Spinel は回数が変わり、`x += 1` では止まらない既知バグがある）。`make check` では固定シードの 60 個と例外 3 個（`int-times-check`） |
| 実証「暦の往復」の Ruby 版と CRuby の date ライブラリの一致 | `harness/date_jd_check.rb` がランダムな通日と年月日（無効な日付も含む）で `jd_to_gregorian`・`jd_roundtrip`・`gregorian_to_jd`・`valid_civil?`・`civil_roundtrip` を呼ぶプログラムを CRuby・Spinel・Lean(cruby)・Lean(spinel) で実行して比較し、同じ値で Ruby 版と CRuby の date ライブラリ（C 実装の `Date.jd`・`Date.civil(...).jd`・`Date.valid_civil?`、いずれも `Date::GREGORIAN`）が一致するかを CRuby で確かめる（負の月・日は Date が末尾から数えるため `valid_civil?` の比較から除く）。`make check` では固定シードの 200 組（`date-jd-check`）。2026-12-02 にシード 7 の 1,000 組（Date との比較 4,543 個）で全一致 |
| ブロックなしの `step` が返す ArithmeticSequence（段階81。docs/decisions/2026-12-04-arith-seq.md） | `harness/arith_seq_check.rb` がランダムな始まり・終わり・幅（Integer と Float、逆向き、空列、端を含まない Range、`(a..b) % s`）で ArithmeticSequence を作り、`to_a`・`size`・`first(n)`・`map`・`include?`、Integer だけの列に対する `sum`・`last`・`last(n)` を CRuby・Spinel・Lean(cruby)・Lean(spinel) で比較する。Spinel が配列を返すために食い違う `begin`・`end`・`step`・`exclude_end?`・引数なしの `first`・`==`・`next`・`each` と `each_with_index` の値・端を含まない空列の `last` は、CRuby と Lean(cruby) で比較する（reports/2026-12-04-arith-seq-array.md）。`make check` では固定シードの 150 組（`arith-seq-check`）。2026-12-04 にシード 1・2・4・7・8 の各 300 組で全一致。段階82 から、Integer だけの列の `size`・`last`・`last(n)` が `each` の値の列と一致することは証明済み（`enumr_aseq_size`・`enumr_aseq_last`・`enumr_aseq_last_n`。docs/decisions/2026-12-04-aseq-size-last.md）。差分テストで確認するのは、その式と CRuby の式が同じことと Float が絡む列である。段階83 から、Integer だけの列の `sum` と引数1つのブロックの `map` も証明済み（`enumr_aseq_sum`・`enumr_aseq_map_blk1`。docs/decisions/2026-12-04-aseq-sum.md）。段階84 から、キーワード引数の `step`（`to:` を含む形）と終わりのない列（`b.step`・`b.step(nil, s)` の `first(n)`・`first`・`size`・`take`・`find`・`break` で止める `each`・ブロック付き呼び出し）も3者で比較し、Spinel が異なる `by:` だけの形・Float が絡む終わりのない列へのブロック付き呼び出し・Float 無限大の終わり・`next`・`last` の RangeError などは CRuby と Lean(cruby) で比較する（reports/2026-12-04-step-by-only.md ほか束 T26。docs/decisions/2026-12-04-endless-step.md）。段階85 から、Integer の終わりのない列の `next`・`peek` も3者で比較し、終わりのない列の `first(n)`（`n ≥ 1`）・`next`・`peek` は証明済み（`enumr_aseq_inf_first`・`enumr_aseq_inf_next`・`enumr_aseq_inf_peek`。docs/decisions/2026-12-05-endless-aseq.md）。段階86 から、終わりのない列の `take(n)`・`find`・`take_while` も証明済み（`enumr_aseq_inf_take`・`enumr_aseq_inf_find`・`enumr_aseq_inf_take_while`。docs/decisions/2026-12-05-endless-take-chunk-raise.md）。差分テストが確かめるのは、Float が絡む列と `each_with_index` など未証明の使い方である |
| サブセット内のランダムなプログラムでの振る舞い | `harness/fuzz.rb`（docs/decisions/2026-11-29-fuzzer.md）が型の付くランダムなプログラムを CRuby・Spinel・Lean(cruby)・Lean(spinel) で実行して分類し、不一致を縮小する。`make check` では固定シードの 60 本（`fuzz-smoke`）。プログラム生成器の AST と Prism による再パース結果の一致も毎回確かめる。段階13から Proc（キャプチャした変数を共有する proc / lambda、`call`、`&b` を受け取るメソッドとブロック・`&q` での呼び出し、lambda の `return`）も生成し、キャプチャ変数の解析（`cvar` / `cassign`）を生成器側でも行って Prism の結果と照合する（2026-12-01 に Proc を含む 1100 本で新しい種類の不一致なし）。段階14から、yield で呼ばれるブロックの `return (e) if c`、`&b` のブロックの `break (e) if c`、`((e) % 10**15).floor(-k)` などの Integer 丸めを追加（2026-12-01 にシード 41 の 300 本とシード 42 の Proc あり 300 本で新しい種類の不一致なし）。段階15から、約3割のプログラムに `begin w -= 1; ...; end while (w > 0)`（または `until`）を追加（2026-12-01 にシード 41 の 300 本で新しい種類の不一致なし）。段階16から、約3割のプログラムに、proc の `return (e) if c` を使うメソッドとその proc を受け取って呼ぶメソッドを追加（2026-12-01 にシード 41 の 300 本で新しい種類の不一致なし。シード 42 の Proc あり 300 本で Spinel のコンパイルエラーが1件。段階17で手動縮小し、2つの Spinel バグ `yield-block-return-nilable`・`proc-arg-yield-poly` に分類）。段階17から、約3割のプログラムに Integer キーの Hash リテラル・`fetch`・`size`・`[]=`・`delete`・`each do |k, v|` を追加（2026-12-01 にシード 41 の 60 本・シード 43 の 120 本・シード 42 の Proc あり 60 本で、新しい Spinel バグ `hash-fetch-nilable-default` を1件発見して分類。ほかに新しい種類の不一致なし）。段階18から、約3割のプログラムに Integer 配列と Hash の `sum`・`sum { }`・`select { }.sum`・`reject { }.sum`・`h.map { }.sum`・`h.select { }.size`・`h.sum { }` を追加（2026-12-01 にシード 7・11 の 400 本で、新しい Spinel バグを2件発見。`hash-fetch-default-lazy` は分類し、空の `{}` のコンパイル拒否は生成を避けた。ほかに新しい種類の不一致なし）。段階19から、`a.count`・`a.count { }`・`h.count { |k, v| }`・`a.min`・`a.max`・`a.sort[0]`・`a.inject { |x, y| }`・`a.inject(1) { |x, y| }` を追加（2026-12-01 にシード 7・11 の 400 本で段階19 のメソッドによる不一致なし）。段階20から、`a.each_with_index { |x, y| e }.size` と、Hash をそのまま出力する `puts(h)` を追加（2026-12-01 にシード 7 の 150 本・シード 11 の 250 本で段階20 による不一致なし）。段階21から、配列をそのまま出力する `puts(a)` と、配列・Hash を入れ子にした配列の `to_s` を追加（2026-12-01 にシード 21・22 の 400 本で段階21 による不一致なし。シード 22 の 45 本目で段階21 と無関係な未分類の差 `nil % x` の例外クラスが1件出たため、段階22 で手動縮小し Spinel バグ `binop-nil-arg-checked-first` に分類。段階22 で同じシードの 120 本を再実行して新しい種類の不一致なし）。段階29から、整数式の途中に `p(e)` も約 4% 挟む（2026-12-01 にシード 1〜5 の 300 本で新しい種類の不一致なし） |
| 読む前の文面の書き換え（`harness/source_rewrite.rb`。書き換えるものの一覧は、そのファイルの終わりの `PASSES`。docs/decisions/2026-12-23-source-rewrite.md） | `harness/source_rewrite_check.rb` が、書き換えで文面が変わるプログラム（`tests/programs/` と Spinel のテスト全体）の前と後を CRuby で動かし、stdout・終了ステータス・例外のクラスとメッセージが同じかを比べる。`make check` の `source-rewrite-check` は 10 本に1本を動かし、書き換えを変えたときは全部を動かす。書き換えごとのランダムな差分テストもある。それぞれの範囲と検査は、2026-12-24 までが [trust-boundary/source-rewrite.md](trust-boundary/source-rewrite.md)、以後が [trust-boundary/changes/](trust-boundary/changes/) |
| クラスの表を使う読み方（`harness/world_reader.rb`。いまの読み方で動かないプログラムだけに使い、定理の対象には使わない。docs/decisions/2027-01-01-class-world-reader.md） | `harness/world_check.rb`（`make check` の `world-check`）が、テストプログラム集の一部と、クラスの仕組みをランダムに組み合わせたプログラムを、この読み方で動かして CRuby と比べる。途中で対象外になったものは、そこまでの出力を比べる |
| `Thread` を使うファイルの結果が、切り替わる順によらないこと（docs/decisions/2026-12-24-thread.md） | `harness/thread_check.rb`（`make check` の `thread-check`）が、順による文も混ぜたランダムなプログラムのうち読めたものを、CRuby では行の切れ目に `Thread.pass` か短い `sleep` を乱数で差し込みながら、Spinel ではそのまま、それぞれ何度も動かし、どの回も意味論と同じ出力になるかを見る。読まないものの中に、回によって出力が変わるものがあることも確かめる（差し込みが効いている印）。すべての順を試すものではない |
| `harness/ast.rb` が手動で写している表と、レシーバなし呼び出しの解釈が頼る表（2026-12-04。docs/decisions/2026-12-04-receiverless-calls.md） | `harness/tables_check.rb`（`make check` の `tables-check`）が次の3点を確かめる。(1) 生成物 `harness/core_methods.rb`（Object・Kernel・main が持つメソッド名と、self になりうる組み込みクラス・モジュールが Object より手前で持つメソッド名、2026-12-05 からは `C.new` を読まない組み込みクラス・モジュールの名前 `CLASSES`）が、固定した CRuby を何も読み込まず起動して調べた結果と一致すること。(2) `harness/ast.rb` の `EXC_CLASSES`・`IS_A_CLASSES`・`OPEN_CLASSES`・`GEN_NAMES` が意味論の定義（`spinel-sem tables` が出力する。例外クラスは `isExcClass`、ほかは `builtinClassNames`・`openableClasses` と `builtinMethodNames`・`tableOnlyNames`・`structGenNames`）と一致し、`TOP_RESERVED` が意味論の `reservedMethodNames` を含むこと。(3) `harness/implicit_calls_probe.rb` が固定した CRuby で実測した「Ruby が値に暗黙に問い合わせる名前」（意味論が組み込みの値に持つメソッドと演算子を、52 種類の値・引数 0〜3 個・ブロック 12 通りで総当たりし、構文の形も流す。現在 18 個）が、いずれもトップレベルに定義できない名前であること。実測は総当たりの範囲内に限られる |

比較対象は stdout・終了ステータス・例外クラス。

意味論の段階ごとの範囲と、意味論の対象外にした項目は [trust-boundary/semantics.md](trust-boundary/semantics.md)。

## 既知の差分・意味論の対象外（注釈つきで分類）

| 注釈 | 内容 | テストプログラム |
| --- | --- | --- |
| `# known-diff: spinel-int64-overflow` | CRuby と Spinel の差分。Spinel は int64 を超えると `RangeError` で exit 1 になる。Lean の Spinel モードはこれを再現する | `fib_acc_92.rb`, `fact_25.rb`, `overflow_after_output.rb`, `div_overflow.rb`, `object_overflow.rb`, `op_assign_overflow.rb` |
| `# known-diff: spinel-to_i-overflow` | `String#to_i` の結果が int64 を超えると、Spinel は `RangeError`（CRuby は多倍長）。Lean の Spinel モードはこれを再現する | `string_to_i_overflow.rb` |
| `# known-diff: spinel-float-to-i-bignum` | int64 に収まらない Float を `to_i`・`round` などで Integer に変換すると、CRuby は多倍長、Spinel は `RangeError`。Lean はモードごとに再現する | `float_to_i_big.rb` |
| `# known-diff: spinel-float-mod-sign-underflow` | `Float#%` で積 `y * mod` が 0 にアンダーフローすると、CRuby は符号を合わせず（右辺が正でも負の結果）、Spinel は合わせる。Lean はモードごとに再現する | `float_mod_underflow.rb` |
| `# known-diff: spinel-float-round-negative-digits-double` | 負の桁数の `Float#round` を Spinel は倍精度で計算するため、2^53 を超える値などで CRuby と異なる。Lean の Spinel モードは、int64 に収まらない結果を対象外にする（`lean-out-of-model: spinel` も併記） | `float_round_neg_digits.rb`, `float_floor_ceil_neg_digits.rb`（負の桁数の `floor` / `ceil` も同じ） |
| `# known-diff: spinel-float-round-15-digits-decimal` | 15 桁以上の `Float#round(n)` を Spinel は10進文字列へ直して丸めるため、CRuby（有理数計算）と異なる値になることがある。Lean の Spinel モードは Spinel の計算（正確な10進の丸め）を写す | `float_round_digits15.rb` |
| `# known-diff: spinel-array-sum-float-init` | Float の初期値を渡した `Array#sum`（`[0.1, 0.2, 0.3].sum(0.0)`）について、CRuby の `rb_ary_sum` は補正なしの `+` で足し、Spinel は Kahan-Babuska 補正付きで足す（Enumerable の `sum(0.0)` は CRuby も補正する）。Lean の Spinel モードも Spinel と同じ値にする（`reports/2026-12-01-array-sum-float-init.md`） | `float_sum_init.rb` |
| `# lean-out-of-model: spinel` | Lean の Spinel モードでは挙動を定めない | `opassign_promoted_index.rb`（`while` の中で増える変数に配列の要素を掛ける形。どの型になるかを言い切れない）, `range_sum_overflow.rb`（Range#sum のあふれ。CRuby との `known-diff` も併記） |
| `# lean-out-of-model: cruby` | Lean の CRuby モードでは挙動を定めない（CRuby の結果が libc の `qsort_r` など環境で変わるもの）。Spinel と Lean の Spinel モードは比べる。docs/decisions/2026-12-22-sort-enumerator-rest.md | `sort_block_ties.rb`（等しい組のある `sort { }`） |
| `# spinel-refuses: <理由>` | CRuby では動くが Spinel がコンパイルしない（Spinel の制約により spinelean の Ruby の外）。Spinel が `SpinelCompileError` になるか、実行時に `NoMethodError`・`NotImplementedError` で落ちることを期待し、CRuby と Lean(cruby) の一致を確かめる（動くようになったら STALE） | `yield_recursive.rb`（ブロックを使って再帰するメソッド）, `case_range_big_pattern.rb`（int64 の外を端にした Range。Spinel は Range の両端を int64 で持つ） |
| `# spinel-bug: <reports/ の下書き（非公開の Artifact「Spinel バグ報告の下書き」の中のパス）>` | 発見した Spinel バグの回帰テスト用。Spinel が Lean(spinel) とも CRuby とも異なることを期待する（修正されたら STALE） | `spinel_bug_call_arg_order.rb`, `spinel_bug_const_divisor.rb`, `spinel_bug_empty_interp.rb`（空の式展開でコンパイラが異常終了）, `spinel_bug_times_receiver.rb`（`n.times` のブロック内で n を書き換えると回数が変わる）, `spinel_bug_blockless_yield.rb`（ブロックなしでしか呼ばないメソッドの `yield` の値型が決まらず C がコンパイルできない）, `spinel_bug_yield_args_skipped.rb`（ブロックなしで呼ばれたメソッドの `yield(e)` が e を評価しない）, `float_round_neg_zero.rb`（桁数がリテラルの `round(n)` が `-0.0` を `0.0` にする）, `float_round_poly.rb`（poly の `round(n)` が CRuby の補正を行わない）, `yield_block_return_nilable.rb`（nil になりうる値を yield するメソッドに `return` するブロックを渡すと C がコンパイルできない）, `proc_arg_yield_poly.rb`（proc を引数に渡すメソッドの `yield` の型）, `hash_fetch_nilable_default.rb`（値が nil になりうる Hash で、nil になりうるデフォルト値の `fetch` が C でコンパイルできない）, `enum_capture_spinel.rb`（配列の `reject` と Hash の `select`・`reject` がブロック後の値を使う）, `hash_map_add_key.rb`（Hash の `map` で新しいキーを追加しても RuntimeError にならない）, `range_sum_huge.rb`（要素数が 2^30 個を超える `Range#sum`）, `hash_fetch_default_lazy.rb`（キーが存在すると `fetch` のデフォルト値の例外が発生しない）, `empty_hash_literal_key.rb`（空の `{}` のキーが String になりコンパイルを拒否する）, `empty_range_inject.rb`（空の Range の初期値なし `inject` が始点を返す）, `spinel_bug_find_index_array_miss.rb`（配列を値に渡した `find_index` が見つからないと TypeError）, `spinel_bug_arith_seq_array.rb`（ブロックなしの `step` が ArithmeticSequence ではなく配列になる） |

期待した差分が消えると `STALE` として失敗するため、注釈の消し忘れも検出できる。

### 64ビットの境界とメモリの大きさ

- 添字・個数・長さに渡した Integer が `long` に収まらなければ、意味論も RangeError にする。境界の値は `make boundary-int-check` が
  CRuby・Spinel と比べる（docs/decisions/2026-12-24-boundary-ints.md）
- 結果か、先に作る入れ物が 2^30 個を超える呼び出し（`"x".ljust(2**62)`・`1 << 2**62` など）は意味論の対象外にする。NoMemoryError になるかどうかが、
  環境のメモリの大きさで変わるため
- `size` のない受け手（自作の Enumerable、終わりが数でない Range）の `each_slice(n)`・`each_cons(n)` も、CRuby が長さ n の配列の場所を先に取るので、
  2^30 < n < 2^60 は意味論の対象外にする。2^60 以上は配列の長さの上限（`ARY_MAX_SIZE`）を超え、メモリの大きさによらず ArgumentError になるので、
  意味論も ArgumentError にする。Spinel は場所を取らないので、Spinel モードはどの n でも値を返す（docs/decisions/2026-12-25-argument-errors.md）

## 信頼する基盤（TCB）

- Lean 4.36.0 のカーネルと標準ライブラリ（`lean/lean-toolchain` で固定）。段階6から、コアの IEEE 754 論理モデル `Float.Model`（`Init/Data/Float/Model`）も意味論の定義に組み込んでいる。`Float.Model` が IEEE 754 の round-to-nearest-even を正しく定義していることは Lean 側でも未証明であり、CRuby / Spinel との差分テスト（`float-check`）で確かめている
- 外のプロジェクトがリリースした版の spinelean に依存するとき（`spinelean init`）、Lake はタグの GitHub Release からビルド済みの意味論（`.olean` と spinel-sem）を落とし、意味論と補題をそのプロジェクトのカーネルでは確かめ直さない。信頼するのは、タグの push で GitHub Actions（`.github/workflows/release-build.yml`）が公開リポジトリのソースからビルドした成果物。プロジェクトの定理（`Proofs/`）はこれまでどおり手元のカーネルが確かめる。`.lake/packages/spinelean/lean/.lake` を消してから `lake build --no-cache` を流せばソースからビルドして全部確かめる（`--no-cache` だけでは、落としてあるものをそのまま使う）（docs/decisions/2026-12-17-release-build.md）
- CRuby 4.0.4 / Spinel 2026.11.29+11034（3e1072e301）を差分テストの基準としている。意味論の正しさの根拠はこの2つとの一致にある
  （Float の `**` は CRuby・Spinel とも C の `pow` を呼ぶ。意味論は正しく丸めた値を返し、丸めの境目から 3/64 ULP より近い値は対象外にするので、一致の根拠には glibc の `pow` の誤差の上限 0.54 ULP（sysdeps/ieee754/dbl-64/e_pow.c の注記）も入る。docs/decisions/2026-12-15-float-pow.md）
  （`Math.exp`・`log`・`log2`・`sin`・`cos` も C の関数で、意味論は正しく丸めた値を返し、丸めの境目から 1/16 ULP より近い値は対象外にするので、一致の根拠には glibc 2.39 の注記の誤差の上限（exp 0.511・log 0.519・log2 0.547・sin/cos 0.548 ULP）も入る。docs/decisions/2026-12-15-math-functions.md・2026-12-15-math-module.md）
  （`Math.sinh`・`cosh`・`tanh`・`asinh`・`acosh`・`atanh`・`cbrt`・`log10`・`log1p`・`expm1`・`erf`・`erfc`・`gamma`・`lgamma` は glibc の誤差が大きいので、glibc の計算の手順を `MathLibmOps.lean` に写し、写した結果が正しく丸めた値と同じときだけ値を決める。一致の根拠には、写した手順が glibc 2.39 と同じことも入る。docs/decisions/2026-12-22-math-libm-rest.md）
  （並べ替えが `<=>` やブロックを呼ぶ順は、CRuby では libc の `qsort_r` の手順で決まり、libc の版で変わる。意味論の CRuby モードは、2つまでなら順を決め、3つ以上は結果が順によらないときだけ値を決める。Spinel モードは、Spinel が C のコードに持つマージソートの手順を `sortAnyO` に写したもので、固定したコミットの Spinel と同じ手順であることは `make object-order-check`（`sort`・`sort!`・`sort_by` が呼んだ順も比べる）で支える。docs/decisions/2026-12-26-object-order.md）
- Ruby ソース → 意味論の AST の変換（2026-11-30 から本命定理の信頼する基盤。`docs/decisions/2026-11-30-ruby-lift.md`）: `harness/source_rewrite.rb`（読む前に、キーワード引数など意味論の AST に形がない書き方を、同じに動く Ruby の文面に書き換える。元のままで読めるファイルには使わない。2026-12-23 から。書き換えごとの説明は [trust-boundary/source-rewrite.md](trust-boundary/source-rewrite.md) と [trust-boundary/changes/](trust-boundary/changes/)。誤りがあれば、元と違うプログラムについての証明になる）、Prism 1.8.1（CRuby 4.0.4 同梱）、`harness/ast.rb`（Prism → JSON。String の `encoding` は `harness/string_encoding.rb` が作り方をたどって決める。クラスの本体の途中で動くコード（フック・本体の文）と、クラスの関数の継承・`extend`・`super` は `harness/ast_class_body.rb` が、Ruby と同じ順に動く定義と式の並びにする。段階ごとに足した読み替えと、CRuby と食い違うのを避けるために読まない判定を含む）、`SpinelRun.decodeProgram`（JSON → AST）。`harness/ast.rb` の読み替えと判定の段階ごとの記録は、段階115までが [trust-boundary/ast-history.md](trust-boundary/ast-history.md)、以後が [trust-boundary/changes/](trust-boundary/changes/) の「信頼する基盤」の節。
  - `ARGV` は最初の文の前に作る配列の定数として読む。`program` の定理は引数なしで起動したときのもので、引数を渡したときのことは `programWith args` の定理だけが言う。後者は、引数がどれも正しい UTF-8 で、UTF-8 のロケールで起動し、`ARGV` に順番どおり入ることを前提にする。引数の文字列は、`frozen?` か FrozenError を書いたプログラムでだけ凍結した String にする。docs/decisions/2026-12-23-argv-theorems.md・2026-12-23-argv-frozen.md。
  - `require_relative` で分かれたプログラムは、読む前に `harness/required_files.rb` が1つの文面にする。定理の `program` は、最初に動かすファイルと、
    読み込むファイルを全部合わせたもの。つなげても同じに動くことは `harness/required_files_check.rb` のテストで支える（docs/decisions/2026-12-25-required-files.md）
  - 標準入力と `ENV` は、`harness/source_rewrite_input.rb`（1文字・バイト数・区切りで読む形は `source_rewrite_input_pieces.rb`）が行の配列と Hash の読み書きに書き換える。`program` の定理は空の標準入力と環境変数なしで起動したときのもので、ほかの入力のことは `programWith input` の定理だけが言う。正しい UTF-8 の入力を前提にする。docs/decisions/2026-12-23-stdin-env.md。
  - ローカル時間の Time は、環境の時差を外の入力（`ProgramInput` の `zone`、秒）として読む。**時差はプログラムの間ずっと同じ、という前提**を置くので、夏時間のある地域で動かしたときのことは、どの定理も言わない。`program` の定理は時差 0 で起動したときのもの。docs/decisions/2026-12-25-time-zone-input.md。
  - 値で結果が変わりうる乱数（`rand`・`Random.new(42)`・`shuffle`・`sample`）は、値を作る整数の列を外の入力（`ProgramInput` の `random`）として読む。列を1つ決めた定理は、乱数がその値だったときのことだけを言う。**本物の乱数がどの値を出しても、それを作る列がある、という前提**で、すべての列についての定理が、どの乱数でも成り立つことを言う。同じ種の2つの列が同じになることは、同じ順に同じ取り出し方をしたときだけ使う。docs/decisions/2026-12-25-random-input.md。
  - いまの時刻（`Time.now`・引数のない `Time.new`・`Process.clock_gettime`）は、読むたびに外の入力（`ProgramInput` の `clock`、ナノ秒の列）の先頭を取り出す。列を1つ決めた定理は、時計がその値を返したときのことだけを言う。時計が戻らないことや、読む間にどれだけ進むかは、前提に書かないかぎり仮定しない。`Process.clock_getres`・`Process.times`・プロセス番号・開いたファイルの番号（`fileno`）も同じ列から読む（docs/trust-boundary/changes/2026-12-29-file-streams.md）。docs/decisions/2026-12-25-current-time-input.md。
  - `RUBY_ENGINE`・`RUBY_VERSION` など、動かす処理系を知らせる定数は、外の入力（`ProgramInput` の `ruby`、文字列の列）から読む。列を1つ決めた定理は、その名前と版の処理系で動かしたときのことだけを言う。docs/decisions/2026-12-27-core-calls.md。
  - `Thread` は、`harness/source_rewrite_threads.rb` が、`Thread.new` のところで本体を最後まで動かす1本のプログラムに書き換える。Lean の定理は、この1本のプログラムについてだけ言う。**どの順に切り替わっても同じ結果になることは、Lean の証明ではない。** 次の条件を満たすと文面から判定できたファイルだけを読み、その判定（`harness/source_rewrite_thread_effects.rb`）を信頼する: スレッドは、(1) 作ってすぐに `join`・`value` で待つか、(2) 本体とそこから呼ぶメソッドが外を書き換えず、出力も入力もしない。(2) では、同じ `Mutex` の `synchronize` の中で負でない Integer を足し込むこと、1本が積んで1本が待つ `pop` で取り出す `Queue` を使うこと、そのスレッドだけが書き込む配列・Hash に書くこと（`harness/source_rewrite_thread_queues.rb`）、いくつものスレッドが書き込む入れ物を決まった形で使うこと（`harness/source_rewrite_thread_shared.rb`、docs/decisions/2026-12-25-sync-classes.md）だけは許す。待つ前に、本体が読むものを書き換えたり、途中の和・入れ物・`Queue` の長さなどを読んだりすると、意味論の対象外で止まる。検査は `harness/thread_check.rb` が、行の切れ目に切り替わりを乱数で差し込んで CRuby と Spinel で何度も動かすもの。何度動かしても同じだったことしか言えず、1行の中の切り替わり、めったに起きない順、生成しない書き方の抜けは見つけられないことがある（docs/decisions/2026-12-24-thread.md）
  - `File`・`Dir`・`IO.pipe` は、`harness/source_rewrite_files.rb` が、中身をプログラムの中に持つ代わりのクラスに書き換える。Lean の定理は、この代わりのクラスを使うプログラムについて言う。**書き込みが失敗しないことと、ほかのプログラムが同じファイルを触らないことは、定理に出てこない前提。** はじめからあるファイルで結果が変わる形（作っていないファイルの `File.exist?`、読むだけや追記で開くこと）は、意味論の対象外で止まる。例外は2つ: 自分のソース（`__FILE__`）は、読んだときの文面のまま変わらないものとして読む。`File.delete(x) if File.exist?(x)` と `Dir.mkdir(x) unless Dir.exist?(x)` は、x があれば消せるふつうのファイル・使えるディレクトリだったものとして読む（docs/trust-boundary/changes/2026-12-29-file-streams.md）。前提の全部は docs/trust-boundary/changes/2026-12-25-program-files.md。検査は `harness/file_check.rb` が、毎回、新しい空のフォルダで動かすもの
  - ディレクトリの中身が並ぶ順は、外の入力（`ProgramInput` の `random`）の列で決まる並べ替えとして読む。列を1つ決めた定理は、その順だったときのことだけを言う。docs/trust-boundary/changes/2026-12-25-directories.md。検査は `harness/directory_check.rb`
  - ファイルの時刻・inode・持ち主と、起動したときの umask は、時計と同じ外の入力（`ProgramInput` の `clock`）の列から読む。列を1つ決めた定理は、その値だったときのことだけを言う。起動したときの umask は、持ち主の権限を減らさないものとする。docs/trust-boundary/changes/2026-12-25-file-stat.md。検査は `harness/file_stat_check.rb`
  - `IO::Buffer` は、`harness/source_rewrite_io_buffer.rb` が、中身を String に持つ代わりのクラスに書き換える。**Linux の x86-64 で動くことと、メモリの確保が失敗しないことは、定理に出てこない前提。** docs/trust-boundary/changes/2026-12-25-io-buffer.md。検査は `harness/io_buffer_check.rb`
  - ソケットも同じで、`harness/source_rewrite_sockets.rb` が、同じプログラムの中だけでつながる代わりのクラスに書き換える。**その接続と送受信が失敗しないことと、ほかのプログラムがつながないことは、定理に出てこない前提。** 空いているポートの番号が結果に出る形は対象外で止まる。前提の全部は docs/trust-boundary/changes/2026-12-25-program-sockets.md。検査は `harness/socket_check.rb`
  `spinel-sem lean-src`（AST → `lean/SpinelSem/FromRuby/*.lean` のソース）。
  `fib_rb_*` / `gcd_rb_*` / `Spinelean.*_rb` の定理は「生成した Lean の AST」に対する定理なので、ここが誤ると別のプログラムについて証明していることになる。
  サブセット外の構文は `Unsupported` にするが、変換そのものの正しさは差分テスト（同じ JSON 読み込みを通した AST を CRuby / Spinel と突き合わせる）でしか確かめていない。生成物が現在の Ruby ファイルと一致することは `make check`（`ruby-lean`）が毎回確かめる
- `harness/ast_growth.rb`（2026-12-25）: Spinel が必ず Bignum の型にする計算に印をつける。誤ると、Spinel が RangeError にするところで値が出る。証明の対象の AST は印を使わない。docs/decisions/2026-12-25-int-overflow.md
- `harness/exception_identity.rb`・`harness/nested_eq.rb`（2026-12-27）: `equal?` を書くプログラムの例外に番号をつける位置と、自作の `==` を持つプログラムの `==`・`include?` などの読み方。誤ると、別の例外を同じものと答えたり、自作の `==` を呼ぶ順が変わったりする。`make object-identity-check` で確かめる
- `spinel-sem`（`lean/SpinelRun.lean`）と、実行だけの `spinel-sem-run`（`lean/SpinelRunOnly.lean`）: JSON 読み込み（`lean/SpinelJson.lean`・`lean/SpinelDecode.lean`）と、Lean コンパイラでコンパイルした評価器。差分テストで実行するのはカーネルで検査した定義ではなくコンパイル結果なので、Lean コンパイラも信頼している（テストの根拠に限る。証明は `#eval` / コンパイラに依存しない）。2026-12-04 に追加した `spinel-sem tables`（意味論の定義にある名前の表 `reservedMethodNames`・`builtinClassNames`・`structGenNames`・`openableClasses` と `builtinMethodNames`・`tableOnlyNames`、および名前候補のうち `isExcClass` が例外クラスとするものを JSON で出力する）は、`tables-check` が `harness/ast.rb` の表と照合するためだけに使う
- `bin/spinelean`（段階22）: spinelean のコマンド。`harness/ast.rb`・`spinel-sem lean-src` を呼んで `harness/targets.txt`・`FromRuby/*.lean` を生成するほか、`spinel-sem lean-result`（評価器をコンパイルして実行した結果を Lean の項にする）で全体の出力定理の右辺と fuel を決める。右辺が誤っていれば `lake build` の `run_output`（カーネルの計算）が失敗するため、定理の正しさという点では信頼する基盤に入らない（入るのは上の Ruby ソース → AST 変換だけ）。
  段階23 で追加した、意味論の対象外・fuel 切れで止まったトップレベル文の行を探す処理（先頭から k 個の文だけを実行する）は、ユーザーに場所を知らせるだけで定理にも差分テストの判定にも使わない。
  段階24 で追加した `harness/locate.rb`（意味論の AST に `puts` の印を入れたプログラムを意味論で実行し、印の並びからメソッドやブロック内の停止行と呼び出し経路を組み立てる）も同様に、場所を知らせるためだけに使う。`harness/ast.rb` 自体は変更せず、`@trace` が立っているときだけ `SpinelAst` のメソッドを包むため、定理対象の AST には印が入らない（`make ruby-lean` が生成物と Ruby ファイルの一致を検査する）。
  段階27 で追加した `spinel-sem lean-calls`（`def` の列と `puts f(リテラル, ...)` の列からなるプログラムで、トップレベル呼び出しの引数と戻り値を評価器で計算して Lean の項にする）も同じく、`--by-spec` の呼び出し仕様（`CallSpecs`）の右辺を決めるだけ。値が誤っていれば、`CallSpecs` から全体の出力を示す `program_output_of_calls`（`callsProgramE_correct` で自動証明）か、手動で書く `CallSpecs` の証明が通らない。手動記述部のひな形（`sorry` を含む）も定理の正しさには関わらない（`sorry` は `scripts/check-proofs.sh` と `bin/spinelean specs` が検出して止める）。
  段階28 で追加した `spinel-sem lean-steps`（トップレベルの文を1つずつ意味論で実行し、文ごとの前後状態・結果と文中の呼び出し引数・結果を Lean の項にする）も同じく、`--by-spec` の文ごとの仕様（`Step<i>`・`Call<i>`）の右辺、状態の項（`st<i>`）、自動証明に使う fuel を決めるだけ。項が誤っていれば、`topStep_of_eval`（`decide +kernel`）、`step<i>_of_call`、`program_output_of_steps`（`program_output_of_top` で自動証明）、または手動で書く証明のいずれかが通らない。メソッドを呼ばない文かどうかの判定（深さ 0 の呼び出し先でも同じ結果になるか）も、どの証明形式を選ぶかを決めるだけ。
  段階30 で `lean-steps` が `obj.f(...)`・`C.new(...)`・ブロック付き呼び出しの文も呼び出し形式にした。呼び出し先メソッドの判定（`userTarget`・`userBlockTarget`。`Eval.lean` にあるが意味論の定義には使わない）は、`step<i>_of_call` の証明内で `decide` により確かめ、`dispatchO_of_userTarget`・`blockDispatchO_of_userBlockTarget` で意味論の `dispatchO`・`blockDispatchO` と接続するため、信頼する基盤は増えていない。
  段階31 で `lean-steps` は、呼び出しが式の中に入れ子になった文について、評価順に並べた呼び出しごとの結果（`Call<i>_<j>`）と、そこから文の仕様を示す証明項（`topStep_of_*` の組み合わせ）を生成するようにした。証明項は Lean が検証するため、項や判定（メソッドを呼ばない部分式か、組み込みメソッドか）が誤っていれば `step<i>_of_calls` が通らないだけで、信頼する基盤は増えていない。
  段階32 で、組み込みメソッドへのブロック付き呼び出し（`xs.each { ... }`）と `&` で Proc を渡す呼び出しにも拡張した。組み込みメソッドの計算は `lean-steps` が選んだ fuel の評価器を `decide +kernel` で実行し、`denote_of_eval`（証明済み）で十分大きな深さへ広げる（`topStep_of_blockSend`）。fuel や結果の項が誤っていれば証明が通らないだけで、信頼する基盤は増えていない。
  段階33 で追加した `harness/spinelean_hints.rb`（読めない箇所の説明と書き換え案、予約名メンバーの指摘。予約名は `Eval.lean` から読み込む）と `harness/spinelean_survey.rb`（通常の Ruby プログラムがどれだけ通るかの調査）も、ユーザーに通知するだけで定理にも差分テストの判定にも使わない。`SpinelAst.problems`（読めない箇所をすべて集める）は `SpinelAst.program` と同じ読み方を文ごとに試すだけで、定理対象の AST は `program` が作る
- ランダム差分テストの「既知のバグ」判定（`Fuzz::KNOWN_BUGS`）: Spinel のバグを模倣する書き換え（引数を右から評価、`/` `%` の右辺の定数式をラップアラウンドで畳み込む）を施したプログラムを Lean(spinel) で評価し、Spinel と一致したら既知扱いにする。段階22から、`nil % nil` などで右辺の nil をレシーバより先に検査するバグ（`binop-nil-arg-checked-first`）を、右から評価したうえで右辺に `0 + t` を足して模倣する。段階36から、Hash リテラルの値にある呼び出しの最初の引数をキーより先に評価するバグ（`hash-literal-value-call-before-key`）も模倣する。コンパイルエラーの分類（`COMPILE_BUGS`）には、ブロックの `break` を外す・入れ子の `b.call` の引数を 0 にする・`x op= a[i]` を `x = x op a[i]` にする書き換えも追加した。これらの書き換えは診断用であり意味論には入れない。書き換えが Spinel の実際のバグとずれていると、別のバグを既知として見逃す恐れがある
- 差分テストで Spinel が作った実行ファイルは、段階103 から仮想メモリの上限（`harness/runners.rb` の `SPINEL_RUN_MEM`、既定 4 GiB）つきで動かす。Spinel が終わりのない列を配列で作ってメモリを使い切る形で、コンテナごと止まるのを防ぐため。上限を越えた実行は異常終了として比べる（判定の基準は変えていない。docs/decisions/2026-12-05-endless-with-index.md）
- 差分テストの比較は、2026-12-19 から CRuby・Spinel・意味論の出力の `#<名前:0x` と16桁の16進数（オブジェクトのアドレス）を `0x0000000000000000` に置き換えてから比べる（`harness/runners.rb` の `normalize_addresses`）。ユーザーのクラスの既定の `inspect`・`to_s` は実行ごとに違うアドレスを書き、意味論は固定の文字列を書くため。アドレスを値として使う形（既定の `obj.inspect` の結果の文字列、式展開など）は意味論の対象外にしてある（docs/decisions/2026-12-19-user-inspect.md）
- 現状 `make check` は、Lean ビルド、禁止構文と axiom の検査（ソースの文字列検査と全定数の検査 `scripts/AxiomAudit.lean`）、`harness/ast.rb` の表照合（`tables-check`）、Ruby ファイルから生成した Lean AST の鮮度、CRuby・Spinel・意味論の差分テスト、生成コードの検査、固定シードのランダム差分テストを実行する。CI（GitHub Actions）は使わず、ローカル実行を基本とする

## 証明の外にあるもの（今後）

- AST → Ruby ソースの文字列化（Prism の再パースで検査している。証明はしない）
- `spinel-sem lean-src` が出力する読める形の Lean コード（`FromRuby/*.lean` の `Code` 名前空間）は信頼する基盤に入らない。生成物内で `denote call «m».body = Code.«m» call` を証明するため、翻訳と異なるコードを出すとビルドが失敗する
- `spinel-sem gen` の AST → JSON 変換（`encodeProgram`）。再パースの比較相手なので、ここが誤ると検査を素通りする恐れがある
- Spinel のコンパイラとランタイム
