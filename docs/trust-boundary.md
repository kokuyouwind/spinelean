# 信頼の境界

何が「証明済み」で、何が「テスト済み」で、何が「信頼する基盤」（TCB。定理の前提条件とは別のもの）かをまとめた一覧。信頼する基盤が増減したら更新する。

このファイルには主要な定理・テスト方法・信頼する基盤をまとめ、長い一覧は `docs/trust-boundary/` に分割した（2026-12-04）。

| ファイル | 中身 |
| --- | --- |
| [trust-boundary/lemmas.md](trust-boundary/lemmas.md) | 段階ごとの補題と、Ruby ファイルごとの仕様定理（`Specs/`）の一覧 |
| [trust-boundary/statement-history.md](trust-boundary/statement-history.md) | 段階ごとに意味論の定義を広げた際、凍結した主張と既存補題の文面がどう変わったか（あるいは変えていないか）の記録 |
| [trust-boundary/semantics.md](trust-boundary/semantics.md) | 段階ごとの意味論の範囲・意味論の対象外・テストプログラム |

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

定理が言っていないことは、意味論（`Eval.lean`）が CRuby / Spinel の実際の挙動と一致すること（差分テストで確かめる）、AST → Ruby ソースの文字列化が正しいこと（Prism の再パースで確かめる）、範囲外の入力で Spinel が RangeError になること（`GenCodegenExact` / `CodegenExact` で示した）の3点。

## テスト済み

| 対象 | 方法 |
| --- | --- |
| Lean の意味論（CRuby モード）と CRuby の一致 | `harness/compare.rb` が `tests/programs/*.rb` を Prism で JSON に変換し、`spinel-sem cruby` と CRuby で実行して比較 |
| Lean の意味論（Spinel モード）と Spinel の一致 | 同じく `spinel-sem spinel` と Spinel バイナリで比較 |
| CRuby と Spinel の挙動の一致 | 同じテストプログラム集を両方で実行して比較 |
| AST → Ruby ソースの文字列化（`lean/SpinelSem/Print.lean`） | `harness/gen_check.rb` が生成ソースを Prism で再パースし、Lean が生成した AST と一致するか検査 |
| DSL から生成したコードの振る舞い | `harness/gen_check.rb` がモデルの値・Lean(cruby/spinel)・CRuby・Spinel を比較。int64 に収まる例ではすべて一致する。境界定理（`CodegenExact` / `GenCodegenExact`）の前提を満たす範囲外の例では、Spinel と Lean(spinel) がともに出力なしの RangeError になることも確かめる。対象は RecFn の fact・fib_acc・alt_squares・lazy_rec（範囲は `InRangeLazy` で判定）に加え、GenFn の fib・ack・pow2・gcd・digits |
| Float（リテラルの丸め・四則演算・比較・変換・`to_s`） | `harness/float_check.rb` がランダムな倍精度の値と演算を並べたプログラムを CRuby・Spinel・Lean(cruby)・Lean(spinel) で実行して比較（`make check` では 1,200 行の `float-check`。2026-11-30 に 30,000 行で全一致）。段階9からは `%` と `round(n)` も生成し、負の桁数の `round` は CRuby と Lean(cruby) だけで比較（2026-11-30 に 10 万行あまりで全一致）。段階13からは `floor(n)` / `ceil(n)` も生成（負の桁数は CRuby と Lean(cruby) のみ。2026-12-01 に 3 万行あまりで全一致）。段階15からは 15 桁以上の `round(n)` も CRuby と Lean(cruby) だけで比較（2026-12-01 にランダム 12,161 件と float-check の 4,500 行で全一致） |
| 実証「to_s と to_i の往復」の Ruby 版と組み込みの一致 | `harness/int_base_check.rb` がランダムな整数・基数・文字列で `int_to_s`・`str_to_i`・`roundtrip` を呼ぶプログラムを CRuby・Spinel・Lean(cruby)・Lean(spinel) で実行して比較し、同じ値で Ruby 版と組み込みの `Integer#to_s(base)`・`String#to_i(base)` が一致するかを CRuby と Spinel で確かめる（意味論は `to_s(base)`・`to_i(base)` を持たない。接頭辞 0x・0b・0o・0d の文字列は除く）。`make check` では固定シードの 300 組（`int-base-check`）。2026-12-02 にシード 2・3 の各 2,000 組で全一致 |
| 実証「Integer#times の裏づけ」の Ruby 版と組み込みの一致 | `harness/int_times_check.rb` がランダムなレシーバとブロック本体（出力・`next`・`break`・ブロック内の `return`・レシーバ変数の書き換え）で `int_times` を CRuby・Spinel・Lean(cruby)・Lean(spinel) で実行して比較し、同じブロックに対する組み込みの `times` が CRuby と意味論で同じ出力になることを確かめる。例外で止まるブロックは 1 つずつ別プログラムにする。Spinel の組み込み `times` とは、レシーバを書き換えないブロックだけで比較する（書き換えると Spinel は回数が変わり、`x += 1` では止まらない既知バグがある）。`make check` では固定シードの 60 個と例外 3 個（`int-times-check`） |
| 実証「暦の往復」の Ruby 版と CRuby の date ライブラリの一致 | `harness/date_jd_check.rb` がランダムな通日と年月日（無効な日付も含む）で `jd_to_gregorian`・`jd_roundtrip`・`gregorian_to_jd`・`valid_civil?`・`civil_roundtrip` を呼ぶプログラムを CRuby・Spinel・Lean(cruby)・Lean(spinel) で実行して比較し、同じ値で Ruby 版と CRuby の date ライブラリ（C 実装の `Date.jd`・`Date.civil(...).jd`・`Date.valid_civil?`、いずれも `Date::GREGORIAN`）が一致するかを CRuby で確かめる（負の月・日は Date が末尾から数えるため `valid_civil?` の比較から除く）。`make check` では固定シードの 200 組（`date-jd-check`）。2026-12-02 にシード 7 の 1,000 組（Date との比較 4,543 個）で全一致 |
| ブロックなしの `step` が返す ArithmeticSequence（段階81。docs/decisions/2026-12-04-arith-seq.md） | `harness/arith_seq_check.rb` がランダムな始まり・終わり・幅（Integer と Float、逆向き、空列、端を含まない Range、`(a..b) % s`）で ArithmeticSequence を作り、`to_a`・`size`・`first(n)`・`map`・`include?`、Integer だけの列に対する `sum`・`last`・`last(n)` を CRuby・Spinel・Lean(cruby)・Lean(spinel) で比較する。Spinel が配列を返すために食い違う `begin`・`end`・`step`・`exclude_end?`・引数なしの `first`・`==`・`next`・`each` と `each_with_index` の値・端を含まない空列の `last` は、CRuby と Lean(cruby) で比較する（reports/2026-12-04-arith-seq-array.md）。`make check` では固定シードの 150 組（`arith-seq-check`）。2026-12-04 にシード 1・2・4・7・8 の各 300 組で全一致。段階82 から、Integer だけの列の `size`・`last`・`last(n)` が `each` の値の列と一致することは証明済み（`enumr_aseq_size`・`enumr_aseq_last`・`enumr_aseq_last_n`。docs/decisions/2026-12-04-aseq-size-last.md）。差分テストで確認するのは、その式と CRuby の式が同じことと Float が絡む列である。段階83 から、Integer だけの列の `sum` と引数1つのブロックの `map` も証明済み（`enumr_aseq_sum`・`enumr_aseq_map_blk1`。docs/decisions/2026-12-04-aseq-sum.md）。段階84 から、キーワード引数の `step`（`to:` を含む形）と終わりのない列（`b.step`・`b.step(nil, s)` の `first(n)`・`first`・`size`・`take`・`find`・`break` で止める `each`・ブロック付き呼び出し）も3者で比較し、Spinel が異なる `by:` だけの形・Float が絡む終わりのない列へのブロック付き呼び出し・Float 無限大の終わり・`next`・`last` の RangeError などは CRuby と Lean(cruby) で比較する（reports/2026-12-04-step-by-only.md ほか束 T26。docs/decisions/2026-12-04-endless-step.md）。段階85 から、Integer の終わりのない列の `next`・`peek` も3者で比較し、終わりのない列の `first(n)`（`n ≥ 1`）・`next`・`peek` は証明済み（`enumr_aseq_inf_first`・`enumr_aseq_inf_next`・`enumr_aseq_inf_peek`。docs/decisions/2026-12-05-endless-aseq.md）。段階86 から、終わりのない列の `take(n)`・`find`・`take_while` も証明済み（`enumr_aseq_inf_take`・`enumr_aseq_inf_find`・`enumr_aseq_inf_take_while`。docs/decisions/2026-12-05-endless-take-chunk-raise.md）。差分テストが確かめるのは、Float が絡む列と `each_with_index` など未証明の使い方である |
| サブセット内のランダムなプログラムでの振る舞い | `harness/fuzz.rb`（docs/decisions/2026-11-29-fuzzer.md）が型の付くランダムなプログラムを CRuby・Spinel・Lean(cruby)・Lean(spinel) で実行して分類し、不一致を縮小する。`make check` では固定シードの 60 本（`fuzz-smoke`）。プログラム生成器の AST と Prism による再パース結果の一致も毎回確かめる。段階13から Proc（キャプチャした変数を共有する proc / lambda、`call`、`&b` を受け取るメソッドとブロック・`&q` での呼び出し、lambda の `return`）も生成し、キャプチャ変数の解析（`cvar` / `cassign`）を生成器側でも行って Prism の結果と照合する（2026-12-01 に Proc を含む 1100 本で新しい種類の不一致なし）。段階14から、yield で呼ばれるブロックの `return (e) if c`、`&b` のブロックの `break (e) if c`、`((e) % 10**15).floor(-k)` などの Integer 丸めを追加（2026-12-01 にシード 41 の 300 本とシード 42 の Proc あり 300 本で新しい種類の不一致なし）。段階15から、約3割のプログラムに `begin w -= 1; ...; end while (w > 0)`（または `until`）を追加（2026-12-01 にシード 41 の 300 本で新しい種類の不一致なし）。段階16から、約3割のプログラムに、proc の `return (e) if c` を使うメソッドとその proc を受け取って呼ぶメソッドを追加（2026-12-01 にシード 41 の 300 本で新しい種類の不一致なし。シード 42 の Proc あり 300 本で Spinel のコンパイルエラーが1件。段階17で手動縮小し、2つの Spinel バグ `yield-block-return-nilable`・`proc-arg-yield-poly` に分類）。段階17から、約3割のプログラムに Integer キーの Hash リテラル・`fetch`・`size`・`[]=`・`delete`・`each do |k, v|` を追加（2026-12-01 にシード 41 の 60 本・シード 43 の 120 本・シード 42 の Proc あり 60 本で、新しい Spinel バグ `hash-fetch-nilable-default` を1件発見して分類。ほかに新しい種類の不一致なし）。段階18から、約3割のプログラムに Integer 配列と Hash の `sum`・`sum { }`・`select { }.sum`・`reject { }.sum`・`h.map { }.sum`・`h.select { }.size`・`h.sum { }` を追加（2026-12-01 にシード 7・11 の 400 本で、新しい Spinel バグを2件発見。`hash-fetch-default-lazy` は分類し、空の `{}` のコンパイル拒否は生成を避けた。ほかに新しい種類の不一致なし）。段階19から、`a.count`・`a.count { }`・`h.count { |k, v| }`・`a.min`・`a.max`・`a.sort[0]`・`a.inject { |x, y| }`・`a.inject(1) { |x, y| }` を追加（2026-12-01 にシード 7・11 の 400 本で段階19 のメソッドによる不一致なし）。段階20から、`a.each_with_index { |x, y| e }.size` と、Hash をそのまま出力する `puts(h)` を追加（2026-12-01 にシード 7 の 150 本・シード 11 の 250 本で段階20 による不一致なし）。段階21から、配列をそのまま出力する `puts(a)` と、配列・Hash を入れ子にした配列の `to_s` を追加（2026-12-01 にシード 21・22 の 400 本で段階21 による不一致なし。シード 22 の 45 本目で段階21 と無関係な未分類の差 `nil % x` の例外クラスが1件出たため、段階22 で手動縮小し Spinel バグ `binop-nil-arg-checked-first` に分類。段階22 で同じシードの 120 本を再実行して新しい種類の不一致なし）。段階29から、整数式の途中に `p(e)` も約 4% 挟む（2026-12-01 にシード 1〜5 の 300 本で新しい種類の不一致なし） |
| `harness/ast.rb` が手動で写している表と、レシーバなし呼び出しの解釈が頼る表（2026-12-04。docs/decisions/2026-12-04-receiverless-calls.md） | `harness/tables_check.rb`（`make check` の `tables-check`）が次の3点を確かめる。(1) 生成物 `harness/core_methods.rb`（Object・Kernel・main が持つメソッド名と、self になりうる組み込みクラス・モジュールが Object より手前で持つメソッド名、2026-12-05 からは `C.new` を読まない組み込みクラス・モジュールの名前 `CLASSES`）が、固定した CRuby を何も読み込まず起動して調べた結果と一致すること。(2) `harness/ast.rb` の `EXC_CLASSES`・`IS_A_CLASSES`・`OPEN_CLASSES`・`GEN_NAMES` が意味論の定義（`spinel-sem tables` が出力する。例外クラスは `isExcClass`、ほかは `builtinClassNames`・`openableClasses` と `builtinMethodNames`・`primEnumrNames`・`structGenNames`）と一致し、`TOP_RESERVED` が意味論の `reservedMethodNames` を含むこと。(3) `harness/implicit_calls_probe.rb` が固定した CRuby で実測した「Ruby が値に暗黙に問い合わせる名前」（意味論が組み込みの値に持つメソッドと演算子を、52 種類の値・引数 0〜3 個・ブロック 12 通りで総当たりし、構文の形も流す。現在 18 個）が、いずれもトップレベルに定義できない名前であること。実測は総当たりの範囲内に限られる |

比較対象は stdout・終了ステータス・例外クラス。

意味論の段階ごとの範囲と、意味論の対象外にした項目は [trust-boundary/semantics.md](trust-boundary/semantics.md)。

## 既知の差分・意味論の対象外（注釈つきで分類）

| 注釈 | 内容 | テストプログラム |
| --- | --- | --- |
| `# known-diff: spinel-int64-overflow` | CRuby と Spinel の差分。Spinel は int64 を超えると `RangeError` で exit 1 になる。Lean の Spinel モードはこれを再現する | `fib_acc_92.rb`, `fact_25.rb`, `overflow_after_output.rb`, `div_overflow.rb`, `object_overflow.rb`, `op_assign_overflow.rb` |
| `# known-diff: spinel-to_i-overflow` | `String#to_i` の結果が int64 を超えると、Spinel は `RangeError`（CRuby は多倍長）。Lean の Spinel モードはこれを再現する | `string_to_i_overflow.rb` |
| `# known-diff: spinel-to_i-0d-prefix` | `"0d12".to_i` は CRuby で 12、Spinel で 0。Lean の Spinel モードは対象外（`lean-out-of-model: spinel` も併記） | `string_to_i_0d.rb` |
| `# known-diff: spinel-float-to-i-bignum` | int64 に収まらない Float を `to_i`・`round` などで Integer に変換すると、CRuby は多倍長、Spinel は `RangeError`。Lean はモードごとに再現する | `float_to_i_big.rb` |
| `# known-diff: spinel-float-mod-sign-underflow` | `Float#%` で積 `y * mod` が 0 にアンダーフローすると、CRuby は符号を合わせず（右辺が正でも負の結果）、Spinel は合わせる。Lean はモードごとに再現する | `float_mod_underflow.rb` |
| `# known-diff: spinel-float-round-negative-digits-double` | 負の桁数の `Float#round` を Spinel は倍精度で計算するため、2^53 を超える値などで CRuby と異なる。Lean の Spinel モードは対象外（`lean-out-of-model: spinel` も併記） | `float_round_neg_digits.rb`, `float_floor_ceil_neg_digits.rb`（負の桁数の `floor` / `ceil` も同じ） |
| `# known-diff: spinel-float-round-15-digits-decimal` | 15 桁以上の `Float#round(n)` を Spinel は10進文字列へ直して丸めるため、CRuby（有理数計算）と異なる値になることがある。Lean の Spinel モードは対象外（`lean-out-of-model: spinel` も併記） | `float_round_digits15.rb` |
| `# known-diff: spinel-array-sum-float-init` | Float の初期値を渡した `Array#sum`（`[0.1, 0.2, 0.3].sum(0.0)`）について、CRuby の `rb_ary_sum` は補正なしの `+` で足し、Spinel は Kahan-Babuska 補正付きで足す（Enumerable の `sum(0.0)` は CRuby も補正する）。Lean の Spinel モードは対象外（`lean-out-of-model: spinel` も併記。`reports/2026-12-01-array-sum-float-init.md`） | `float_sum_init.rb` |
| `# known-diff: spinel-static-class` | 定義より前の `C.new` は CRuby で NameError、Spinel ではコンパイル時に解決されて動く。Lean の Spinel モードは対象外（`lean-out-of-model: spinel` も併記） | `object_undefined_class.rb` |
| `# lean-out-of-model: spinel` | Lean の Spinel モードでは挙動を定めない | `big_literal.rb`, `case_big_pattern.rb`, `while_promote.rb`（Spinel は昇格して CRuby と同じ値）, `while_overflow.rb`（昇格しない形。Spinel は `RangeError` のため `known-diff` も併記） |
| `# spinel-refuses: <理由>` | CRuby では動くが Spinel がコンパイルしない（Spinel の制約により spinelean の Ruby の外）。Spinel が `SpinelCompileError` になることを期待し、CRuby と Lean(cruby) の一致を確かめる（コンパイルできるようになったら STALE） | `yield_recursive.rb`（ブロックを使って再帰するメソッド）, `case_range_big_pattern.rb`（int64 の外を端にした Range。Spinel は Range の両端を int64 で持つ） |
| `# spinel-bug: <reports/ の下書き>` | 発見した Spinel バグの回帰テスト用。Spinel が Lean(spinel) とも CRuby とも異なることを期待する（修正されたら STALE） | `spinel_bug_call_arg_order.rb`, `spinel_bug_const_divisor.rb`, `spinel_bug_empty_interp.rb`（空の式展開でコンパイラが異常終了）, `spinel_bug_times_receiver.rb`（`n.times` のブロック内で n を書き換えると回数が変わる）, `spinel_bug_blockless_yield.rb`（ブロックなしでしか呼ばないメソッドの `yield` の値型が決まらず C がコンパイルできない）, `spinel_bug_yield_args_skipped.rb`（ブロックなしで呼ばれたメソッドの `yield(e)` が e を評価しない）, `float_round_neg_zero.rb`（桁数がリテラルの `round(n)` が `-0.0` を `0.0` にする）, `float_round_poly.rb`（poly の `round(n)` が CRuby の補正を行わない）, `yield_block_return_nilable.rb`（nil になりうる値を yield するメソッドに `return` するブロックを渡すと C がコンパイルできない）, `proc_arg_yield_poly.rb`（proc を引数に渡すメソッドの `yield` の型）, `hash_fetch_nilable_default.rb`（値が nil になりうる Hash で、nil になりうるデフォルト値の `fetch` が C でコンパイルできない）, `enum_capture_spinel.rb`（配列の `reject` と Hash の `select`・`reject` がブロック後の値を使う）, `hash_map_add_key.rb`（Hash の `map` で新しいキーを追加しても RuntimeError にならない）, `range_sum_huge.rb`（要素数が 2^30 個を超える `Range#sum`）, `hash_fetch_default_lazy.rb`（キーが存在すると `fetch` のデフォルト値の例外が発生しない）, `empty_hash_literal_key.rb`（空の `{}` のキーが String になりコンパイルを拒否する）, `empty_range_inject.rb`（空の Range の初期値なし `inject` が始点を返す）, `spinel_bug_find_index_array_miss.rb`（配列を値に渡した `find_index` が見つからないと TypeError）, `spinel_bug_arith_seq_array.rb`（ブロックなしの `step` が ArithmeticSequence ではなく配列になる） |

期待した差分が消えると `STALE` として失敗するため、注釈の消し忘れも検出できる。

## 信頼する基盤（TCB）

- Lean 4.36.0 のカーネルと標準ライブラリ（`lean/lean-toolchain` で固定）。段階6から、コアの IEEE 754 論理モデル `Float.Model`（`Init/Data/Float/Model`）も意味論の定義に組み込んでいる。`Float.Model` が IEEE 754 の round-to-nearest-even を正しく定義していることは Lean 側でも未証明であり、CRuby / Spinel との差分テスト（`float-check`）で確かめている
- CRuby 4.0.4 / Spinel 2026.10.25（2814693f6）を差分テストの基準としている。意味論の正しさの根拠はこの2つとの一致にある
- Ruby ソース → 意味論の AST の変換（2026-11-30 から本命定理の信頼する基盤。`docs/decisions/2026-11-30-ruby-lift.md`）: Prism 1.8.1（CRuby 4.0.4 同梱）、`harness/ast.rb`（Prism → JSON。各段階での拡張は以下のとおり: 段階2から文字列リテラルのエスケープ展開（Prism の `unescaped`）と JSON 文字列の読み書き。段階3からクラス定義、レシーバなし呼び出しのうちクラスメンバーと同名のものを `self.f(...)` として読む変換、組み込み定数と同名のクラスを拒否する判定。段階4から配列リテラル、`attr_writer` / `attr_accessor`、ブロック引数と Prism が決めるブロックローカル変数。段階5から `yield` とクラスメソッドへのブロック付き呼び出し。段階6から Float リテラルソースの仮数・指数分割（CRuby がそれを読んだ値と Prism の値の一致を毎回確認）と `to_f`・`floor`・`ceil`・`round` の呼び出し。段階7から `block_given?`、`next` / `break`（ブロック・while 内かどうかの判定を含む）、トップレベルメソッドへのブロック付き呼び出し。段階8から Proc を作るブロックと `&blk`・`&p`、Proc にキャプチャされる変数の判定（Prism の depth から、どの変数をセルで読み書きし、Proc ごとにどの変数をキャプチャするかを決める）。段階10から `&&`・`||`・`!`・`case/when` と、複合代入の読み替え（`x op= e` → `x = x op e`、`x ||= e` → `x || (x = e)`、`x &&= e` → `x && (x = e)`。`a[i] op= e`・`o.x op= e` はレシーバと添字がローカル変数・`self`・int64 内の Integer リテラルのときのみ）。段階11から Range リテラルと範囲パターン、`until` の読み替え（`until c ... end`・`b until c` → `while !c ... end`）。段階12から `return`（メソッド本体と Proc 本体のみ読み、トップレベルと `initialize` 内は読まない判定を含む）。段階14から、`initialize` 内で `&blk` に書いたブロックの `return` を読まない判定、`f(&proc { ... })` を読まない判定（`f { ... }` と同じ AST になるため）、Integer と Float の `truncate`。段階15から、`begin … end while c`（Prism の `begin_modifier`）を `doWhile` として読む変換、`begin … end until c` の読み替え（→ `doWhile body (!c)`）、rescue / else / ensure のない `begin … end` を文列として読む変換。段階16から、`initialize` 内（lambda 本体を除く）に書いた proc の `return` を読まない判定（段階14の `&blk` のブロックのみの判定を拡張）。段階17から、Hash リテラル（`=>` のペアのみ）と引数 0 または 1 個の `Hash.new` を `Expr.hash` として読む変換、`a[i] op= e` の添字に ASCII String リテラルを許す対応（`h["a"] += 1`）。段階18から、`select`・`filter`・`reject`・`sum` のブロック付き呼び出しと `sum(s) { ... }` の引数。段階19から、`count`・`min`・`max`・`sort` の呼び出しと、`count`・`inject`・`reduce` のブロック付き呼び出し、`inject(init) { ... }` の引数。段階20から、`each_with_index` のブロック付き呼び出し。段階21から、`inspect` の呼び出し。段階29から、レシーバなしの `p(...)` を `Expr.pOut` として読む変換。段階34から、`<<`・`join`・`reverse`・`even?`・`odd?`・`zero?`・`abs`・`chr`・`ord`・`upcase`・`downcase`・`split`・`chars` の呼び出し。段階35から、`upto`・`downto`・`each_char`・`each_slice` のブロック付き呼び出しと `upto(m)`・`downto(m)`・`each_slice(k)` の引数。段階38から、識別子名の Symbol リテラルと `when :a`、`to_sym`、トップレベル定数の代入・読み出し（`A::B`・複合代入・クラス名を値として使う形を読まない判定を含む）、多重代入を値を捨てる位置（最後でない文・トップレベルの文・ループ本体・値を捨てる位置の `if`・`case` の枝・`initialize` 本体・ブロックの値を使わない組み込みブロック）でのみ読む判定（意味論は多重代入の値を nil にしているため、値を使う位置で読むと CRuby と食い違う）。段階39から、後ろの引数のデフォルト値（デフォルト値の式にブロック・制御移動・例外を書かない判定を含む）、`is_a?`・`kind_of?`（組み込みクラスとファイル内で定義したクラスのみ）、`raise` の5形式（組み込み例外クラスのみ）、`begin`・メソッド・ブロック本体の `rescue`・`ensure`（`else`・`retry` は段階41 から読む）、`x rescue y`、`message` の呼び出し。段階40から、`class Integer`・`class Float`・`class String` を開く構文（追加できない名前と `def` のみの判定、開いたクラス内でレシーバなしの組み込みメソッドを `self.m` に読む変換）、`class C < P`（P がファイル内で前に定義したクラスまたは例外クラスかの判定）、`super(args)`・`super` を `P#m(self, args)` の呼び出し（initialize 内では `%ctor = P#initialize(%ctor, args)`）として読む変換（P はクラス定義から決定）、自前の例外クラスの `raise`・`rescue`。段階41から、`rescue` の `else` 節と節本体の `retry` を `rescue_ex` として読む変換（`retry` は rescue 節の本体内のみ。ブロック・proc・メソッド定義・while 条件の中は読まない判定を含む）、トップレベルの `C = Struct.new(:a, ...)`（`do ... end` 内の `def`）と `class C < Struct.new(:a, ...)` を Struct クラスとして読む変換（Symbol のみの引数・Struct がすでに持つメソッド名をメンバーにしない判定・本体にインスタンス変数や `initialize`・`to_s`・`inspect`・`to_a`・メンバーと同名の `def` を書かない判定・Struct クラスを継承しない判定を含む）。段階42から、`C = Data.define(:a, ...)` と `class C < Data.define(:a, ...)` を Data クラスとして読む変換、Data クラスの `C.new(a: e, ...)` をキーがメンバー順のときだけ位置引数として読む変換、`v.with(k: e, ...)` を Hash 1つを渡す `with` 呼び出しとして読む変換、トップレベルの `module M`（`def` のみ。`def self.f`・インスタンス変数代入・`M.new` を読まない判定を含む）と本体での `include M`（前に定義したモジュールのみ）、モジュールメソッド内のレシーバなし呼び出しのうちモジュールと include 先クラスのメンバー名にあたるものを `self.m` として読む変換。段階43から、モジュールの `def self.f` を `smethods` に、`M.f(...)` やモジュール関数内のレシーバなし呼び出し・`self.g` を `call "M.f"` に読む変換、モジュール本体内の定数代入をモジュール定義直後の文 `const_set "M::K"` へ並べ替えて読む変換（本体の `def` は評価で何も起こさないため順は結果に影響しない）、モジュール内の `K` と外の `M::K` を `const "M::K"` に読む変換、`include Comparable` を書いたクラスがあるプログラムでのみ比較演算子を `op_call` に読む変換（`def <=>`・`between?`・`clamp`・組み込みの `<=>` の呼び出し、および Comparable を include するクラスの継承・Struct や Data への include・`def <=>` のないクラスを読まない判定を含む）。段階44から、`include Enumerable` の読み込み（継承・Struct や Data への include・`each` のないクラス・引数のある `each`・`yield` に値を2つ以上渡す `each` を読まない判定を含む。最後の2つは意味論の `ClassDef.enumerableOk` も同様に拒否する）。段階46から、Enumerable 本体の名前（`BUILTIN_ENUM_SENDS`）を組み込み値へのレシーバ付き・ブロック付き呼び出し（引数も含む）として読む変換。段階48から、`x.chunk_while { ... }.to_a`・`x.slice_when { ... }.to_a` を内部メソッド `x.%chunk_while { ... }`・`x.%slice_when { ... }` のブロック付き呼び出しへ読み替える変換（`to_a` のない形と、ブロック直下の `break`・`return` を読まない判定を含む）。段階84から、`x.step(to: e, by: s)`・`x.step(e, by: s)` のキーワード引数を、キー Symbol と値を記述順に並べた内部メソッド `x.%step_kw(:to, e, :by, s)` として読む変換（キーは `to`・`by` のみ。`step` を定義したプログラムでは読まない）。段階47から、`zip`・`minmax`・`minmax_by` の追加と、入れ子のブロック引数分解 `|(k, v), memo|` をその位置の引数 `%d<i>` で受け取って本体先頭に多重代入 `k, v = %d<i>` を置く形へ読み替える変換（さらに深い入れ子・`*`・proc 引数の分解を読まない判定を含む）。段階45から、Enumerable の `min_by`・`max_by`・`sort_by`・`group_by`・`tally`・`uniq`・`to_h`・`each_slice`・`each_cons`・`flat_map`・`collect_concat`・`reverse_each` をレシーバ付きで呼べる名前に追加、`each_with_object`・`step` のブロック付き呼び出しと引数。段階33から、ファイル内で `def` していないメソッドをレシーバなしで呼ぶ記述（`format(...)`・`rand`・未定義の `foo`）を読まない判定（それ以前は読んで意味論が NoMethodError にしていたが、CRuby では Kernel メソッドが動くか NameError になり食い違っていた）。段階49から、レシーバなしの `print(...)` を `Expr.printOut`、`format(fmt, ...)`・`sprintf(fmt, ...)` を `fmt.%format(...)`、`printf(fmt, ...)` を `print(fmt.%format(...))`、文字列リテラル `% 配列のリテラル` を `%format` 呼び出しとして読む変換（同名のメソッドをファイル内で定義していれば読み替えない判定と、引数なしを読まない判定を含む））、`SpinelRun.decodeProgram`（JSON → AST）、段階50から、`x.chunk { ... }.to_a` を内部メソッド `x.%chunk { ... }` のブロック付き呼び出しへ読み替える変換（段階48 と同じ判定）、ブロックなしの `each`・`times`・`upto`・`downto`・`each_char`・`with_index` とブロック付きの `with_index(offset)` を組み込みメソッド呼び出しとして読む変換、`Enumerator.new` を読まない判定、`is_a?(Enumerator)` の読み込み。段階51から、レシーバ付きの `next`・`peek`・`rewind`、およびレシーバなしのブロック付き `loop`（同名メソッド未定義時）を、値を使わない位置なら内部メソッド `%loop`、値を使う位置なら `%loop_v` のブロック付き呼び出しへ読み替える変換。段階60から、直後に `.to_a` を付けない `x.chunk { |e| ... }`・`chunk_while`・`slice_when`（引数なし・ブロックリテラル・`&.` でない・ファイル内に同名メソッドの定義がない）を、ブロックを Proc にした `x.%chunk_e(proc { |e| ... })` などへ読み替える変換（ブロック内の `return`・`break` を読まない判定を含む）。2026-12-04 から、レシーバなし呼び出しの行き先を Ruby と食い違わせないための判定（docs/decisions/2026-12-04-receiverless-calls.md）も含む。具体的には、トップレベルの `def` の名前が Object・Kernel・main の既存メソッド（生成物 `harness/core_methods.rb` の `CoreMethods::OBJECT`）でも、Ruby が値に暗黙に問い合わせる名前やキーワード（`TOP_RESERVED`）でもなく、メソッド名の形式を満たすこと、`block_given?`・`proc`・`lambda` をクラス・モジュール・Struct・Data のメンバーに定義させないこと、さらに self が main でない可能性がある場所（クラス・モジュール本体、Struct.new・Data.define のブロック、そこからレシーバなしで呼ばれうるトップレベルメソッド）では、レシーバなし呼び出しをトップレベルメソッドや Kernel 組み込み（`puts`・`p`・`print`・`format`・`sprintf`・`printf`・`raise`・`loop`・`block_given?`・`proc`・`lambda`）として読む前に、self のクラスが同名のメソッドを持ちうるか（ファイル内のクラス・モジュールメンバーと `CoreMethods::SELF_CLASSES`）を確認し、持ちうるなら読まないことである。これ以前は未確認で、CRuby と意味論で行き先が食い違う例（トップレベルの `def puts`・`def to_ary`、Struct 本体から呼ぶトップレベルの `sum` など 21 通りを実測）を読み込んでいた。これに伴い、段階39・49・51 の「同名メソッドをファイル内で定義していれば読み替えない」のうち、トップレベルに `print`・`format`・`sprintf`・`printf`・`raise`・`loop` を再定義する記述は読まなくなった（クラスメンバーやモジュール関数での定義は従来どおり読む）。規則が参照する表は `make check` の `tables-check` が CRuby・意味論と照合する（上の「テスト済み」）。「暗黙に問い合わせる名前」は実測に加えて CRuby 4.0.4 のソースからも確認した（`harness/implicit_calls_source.rb`。CRuby の版を上げた際に手動で実行する）。トップレベル `def` の名前検査は 2026-12-04 から意味論の `runTop`（`topReservedNames`）にも入れたため、パーサ側が検査を落としても定理と意味論の実行結果は「意味論の対象外」になる（docs/decisions/2026-12-04-top-def-names.md）。段階81から、括弧内に Range リテラルだけがある式の `%`（`(a..b) % s`）を `step` 呼び出しとして読む変換も含む（他の値の `%` は従来どおり。docs/decisions/2026-12-04-arith-seq.md）。段階97から、`when` の範囲パターンの端に Float リテラルを許し（端の一方か両方が Float なら `CasePat.frange`。Float の端は段階6 と同じ仮数・指数の読み方で、負のリテラルは符号を分けて持つ）、Range リテラルの端が Float の式でも読む（意味論の `evalRange` が Float の Range を作る。docs/decisions/2026-12-05-float-range.md）。段階99から、端の一方を書かない Range リテラル（`1..`・`..5`）を、書かれていない端を nil リテラルにした Range の式として読む変換（Ruby の `1..` は `1..nil` と同じ Range。両端のない `(..)` は読まない）と、`when` の範囲パターンで端の一方を書かない形（`80..`・`..59`）を書かれていない端が `RangeLit.nil` の `CasePat.frange` として読む変換（docs/decisions/2026-12-05-endless-range.md）。段階105から、`each`・`each_with_index` のブロックの最後の文を値を使う位置として読む変換（段階38 の「ブロックの値を使わない組み込みブロック」から2つを外した。`xs.map.each { ... }` などで Enumerator が覚えた `map` にブロックの値が返るため）と、値を使う位置の多重代入のうち右辺が2つ以上で左辺と同じ数・名前がすべて違う形を `a, b = x, y; [a, b]` に読む変換（Ruby の値は右辺を並べた新しい配列で、代入のあとの左辺を並べた配列と同じ。docs/decisions/2026-12-06-enumerator-block-value.md）。
  `spinel-sem lean-src`（AST → `lean/SpinelSem/FromRuby/*.lean` のソース）。
  `fib_rb_*` / `gcd_rb_*` / `Spinelean.*_rb` の定理は「生成した Lean の AST」に対する定理なので、ここが誤ると別のプログラムについて証明していることになる。
  サブセット外の構文は `Unsupported` にするが、変換そのものの正しさは差分テスト（同じ JSON 読み込みを通した AST を CRuby / Spinel と突き合わせる）でしか確かめていない。生成物が現在の Ruby ファイルと一致することは `make check`（`ruby-lean`）が毎回確かめる
- `spinel-sem`（`lean/SpinelRun.lean`）: JSON 読み込みと、Lean コンパイラでコンパイルした評価器。差分テストで実行するのはカーネルで検査した定義ではなくコンパイル結果なので、Lean コンパイラも信頼している（テストの根拠に限る。証明は `#eval` / コンパイラに依存しない）。2026-12-04 に追加した `spinel-sem tables`（意味論の定義にある名前の表 `reservedMethodNames`・`builtinClassNames`・`structGenNames`・`openableClasses` と `builtinMethodNames`・`primEnumrNames`、および名前候補のうち `isExcClass` が例外クラスとするものを JSON で出力する）は、`tables-check` が `harness/ast.rb` の表と照合するためだけに使う
- `bin/spinelean`（段階22）: spinelean のコマンド。`harness/ast.rb`・`spinel-sem lean-src` を呼んで `harness/targets.txt`・`FromRuby/*.lean` を生成するほか、`spinel-sem lean-result`（評価器をコンパイルして実行した結果を Lean の項にする）で全体の出力定理の右辺と fuel を決める。右辺が誤っていれば `lake build` の `decide +kernel` が失敗するため、定理の正しさという点では信頼する基盤に入らない（入るのは上の Ruby ソース → AST 変換だけ）。
  段階23 で追加した、意味論の対象外・fuel 切れで止まったトップレベル文の行を探す処理（先頭から k 個の文だけを実行する）は、ユーザーに場所を知らせるだけで定理にも差分テストの判定にも使わない。
  段階24 で追加した `harness/locate.rb`（意味論の AST に `puts` の印を入れたプログラムを意味論で実行し、印の並びからメソッドやブロック内の停止行と呼び出し経路を組み立てる）も同様に、場所を知らせるためだけに使う。`harness/ast.rb` 自体は変更せず、`@trace` が立っているときだけ `SpinelAst` のメソッドを包むため、定理対象の AST には印が入らない（`make ruby-lean` が生成物と Ruby ファイルの一致を検査する）。
  段階27 で追加した `spinel-sem lean-calls`（`def` の列と `puts f(リテラル, ...)` の列からなるプログラムで、トップレベル呼び出しの引数と戻り値を評価器で計算して Lean の項にする）も同じく、`--by-spec` の呼び出し仕様（`CallSpecs`）の右辺を決めるだけ。値が誤っていれば、`CallSpecs` から全体の出力を示す `program_output_of_calls`（`callsProgramE_correct` で自動証明）か、手動で書く `CallSpecs` の証明が通らない。手動記述部のひな形（`sorry` を含む）も定理の正しさには関わらない（`sorry` は `scripts/check-proofs.sh` と `bin/spinelean specs` が検出して止める）。
  段階28 で追加した `spinel-sem lean-steps`（トップレベルの文を1つずつ意味論で実行し、文ごとの前後状態・結果と文中の呼び出し引数・結果を Lean の項にする）も同じく、`--by-spec` の文ごとの仕様（`Step<i>`・`Call<i>`）の右辺、状態の項（`st<i>`）、自動証明に使う fuel を決めるだけ。項が誤っていれば、`topStep_of_eval`（`decide +kernel`）、`step<i>_of_call`、`program_output_of_steps`（`program_output_of_top` で自動証明）、または手動で書く証明のいずれかが通らない。メソッドを呼ばない文かどうかの判定（深さ 0 の呼び出し先でも同じ結果になるか）も、どの証明形式を選ぶかを決めるだけ。
  段階30 で `lean-steps` が `obj.f(...)`・`C.new(...)`・ブロック付き呼び出しの文も呼び出し形式にした。呼び出し先メソッドの判定（`userTarget`・`userBlockTarget`。`Eval.lean` にあるが意味論の定義には使わない）は、`step<i>_of_call` の証明内で `decide` により確かめ、`dispatchO_of_userTarget`・`blockDispatchO_of_userBlockTarget` で意味論の `dispatchO`・`blockDispatchO` と接続するため、信頼する基盤は増えていない。
  段階31 で `lean-steps` は、呼び出しが式の中に入れ子になった文について、評価順に並べた呼び出しごとの結果（`Call<i>_<j>`）と、そこから文の仕様を示す証明項（`topStep_of_*` の組み合わせ）を生成するようにした。証明項は Lean が検証するため、項や判定（メソッドを呼ばない部分式か、組み込みメソッドか）が誤っていれば `step<i>_of_calls` が通らないだけで、信頼する基盤は増えていない。
  段階32 で、組み込みメソッドへのブロック付き呼び出し（`xs.each { ... }`）と `&` で Proc を渡す呼び出しにも拡張した。組み込みメソッドの計算は `lean-steps` が選んだ fuel の評価器を `decide +kernel` で実行し、`denote_of_eval`（証明済み）で十分大きな深さへ広げる（`topStep_of_blockSend`）。fuel や結果の項が誤っていれば証明が通らないだけで、信頼する基盤は増えていない。
  段階33 で追加した `harness/spinelean_hints.rb`（読めない箇所の説明と書き換え案、予約名メンバーの指摘。予約名は `Eval.lean` から読み込む）と `harness/spinelean_survey.rb`（通常の Ruby プログラムがどれだけ通るかの調査）も、ユーザーに通知するだけで定理にも差分テストの判定にも使わない。`SpinelAst.problems`（読めない箇所をすべて集める）は `SpinelAst.program` と同じ読み方を文ごとに試すだけで、定理対象の AST は `program` が作る
- TLC: nightly 2026-11-28 ビルドと CommunityModules 202611191749 を `tla/vendor/` の jar で固定し、`SHA256SUMS` で照合する（TLC の探索結果が正しいことは信頼している）
- ランダム差分テストの「既知のバグ」判定（`Fuzz::KNOWN_BUGS`）: Spinel のバグを模倣する書き換え（引数を右から評価、`/` `%` の右辺の定数式をラップアラウンドで畳み込む）を施したプログラムを Lean(spinel) で評価し、Spinel と一致したら既知扱いにする。段階22から、`nil % nil` などで右辺の nil をレシーバより先に検査するバグ（`binop-nil-arg-checked-first`）を、右から評価したうえで右辺に `0 + t` を足して模倣する。段階36から、Hash リテラルの値にある呼び出しの最初の引数をキーより先に評価するバグ（`hash-literal-value-call-before-key`）も模倣する。コンパイルエラーの分類（`COMPILE_BUGS`）には、ブロックの `break` を外す・入れ子の `b.call` の引数を 0 にする・`x op= a[i]` を `x = x op a[i]` にする書き換えも追加した。これらの書き換えは診断用であり意味論には入れない。書き換えが Spinel の実際のバグとずれていると、別のバグを既知として見逃す恐れがある
- 差分テストで Spinel が作った実行ファイルは、段階103 から仮想メモリの上限（`harness/runners.rb` の `SPINEL_RUN_MEM`、既定 4 GiB）つきで動かす。Spinel が終わりのない列を配列で作ってメモリを使い切る形で、コンテナごと止まるのを防ぐため。上限を越えた実行は異常終了として比べる（判定の基準は変えていない。docs/decisions/2026-12-05-endless-with-index.md）
- 現状 `make check` は、Lean ビルド、禁止構文と axiom の検査（ソースの文字列検査と全定数の検査 `scripts/AxiomAudit.lean`）、`harness/ast.rb` の表照合（`tables-check`）、Ruby ファイルから生成した Lean AST の鮮度、CRuby・Spinel・意味論の差分テスト、生成コードの検査、固定シードのランダム差分テスト、TLC の smoke 仕様を実行する。CI（GitHub Actions）は使わず、ローカル実行を基本とする

## 証明の外にあるもの（今後）

- AST → Ruby ソースの文字列化（Prism の再パースで検査している。証明はしない）
- `spinel-sem lean-src` が出力する読める形の Lean コード（`FromRuby/*.lean` の `Code` 名前空間）は信頼する基盤に入らない。生成物内で `denote call «m».body = Code.«m» call` を証明するため、翻訳と異なるコードを出すとビルドが失敗する
- `spinel-sem gen` の AST → JSON 変換（`encodeProgram`）。再パースの比較相手なので、ここが誤ると検査を素通りする恐れがある
- Spinel のコンパイラとランタイム
