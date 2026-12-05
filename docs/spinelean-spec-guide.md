# メソッドの仕様の書き方（spinelean の Ruby）

spinelean の Ruby の Ruby のファイルについて、`lean/SpinelSem/Specs/<Module>.lean` の「メソッドの仕様（ここから下は手で書き足す）」に
仕様の証明を書くための手引き（段階27・28。docs/decisions/2026-12-01-balas-call-specs.md・docs/decisions/2026-12-01-balas-top-steps.md）。

## 1. 全体の流れ

1. `bin/spinelean check FILE.rb` で spinelean で読めて、意味論で挙動が定まることを確かめる。
2. `bin/spinelean add FILE.rb Module` で定理の対象に登録する。
   - ファイル全体の出力の定理（`program_output`）は、意味論の評価器で計算して `decide +kernel` で自動で証明される。
   - 計算が重すぎると止まって `--by-spec` を案内される（段階26）。
3. 重いものは `bin/spinelean add FILE.rb Module --by-spec`。全体の出力の主張（`ProgramOutput`）だけができ、証明は手で書く。
   トップレベルが `def` と `puts f(リテラル, ...)` だけのプログラムなら、次の 2 つも自動でできる（段階27）。
   - **呼び出しの仕様** `CallSpecs`: トップレベルの呼び出し `f(...)` がそれぞれ、状態を変えずに意味論で計算した値を返すこと
   - **`program_output_of_calls`**: `CallSpecs` から全体の出力 `ProgramOutput` が出ること（自動で証明済み）
   さらに手で書く部分に、メソッドごとの仕様のひな形（`<メソッド名>_call`）と `call_specs`・`program_output` が `sorry` つきで入る。
   それ以外の形（変数への代入・配列・ループ・クラスなどがある）なら、**トップレベルの文ごとの仕様**ができる（段階28。5 節）。
4. `sorry` を埋める。`bin/spinelean specs` が `sorry` の残りと、手で書く定理がそろっているかを知らせる。
5. 埋めたら `bin/spinelean specs` と `make check`（公理の検査は `make check` の `proofs` が全定数について行う）。

`sorry` が残っている間は `make check` が通らない（`scripts/check-proofs.sh` と `bin/spinelean specs`）。main には入れない。

## 2. 何を書けばよいか

`CallSpecs` の形（fib.rb の例）:

```lean
def CallSpecs (m : IntMode) : Prop :=
  ∃ N, ∀ k, N ≤ k →
    (∀ st : St, table methods k "fib" [.int 20] { mode := m, fuel := k } st =
      (.ok (.int 6765), st))
```

- `table methods k f args c st` は「メソッド表 `methods` で `f(args)` を呼んだ結果」。`k` は呼び出しの入れ子の深さの上限（fuel）。
- `(.ok v, st)` は「値 `v` を返し、状態（出力・ヒープ・ローカル変数）を変えない」。
- 手で書くのは、このそれぞれの等式を、**引数について一般の**メソッドの仕様から出すこと。
  具体的な値（`fib 20 = 6765`）を評価器で計算して示すと `decide` と同じく重いので、仕様は引数を変数にして書き、最後に代入する。

メソッドの仕様のひな形（ひな形の `sorry` は 2 か所。返す値と証明）:

```lean
theorem «fib_call» (n : Int) (k : Nat) (c : Ctx) (st : St) :
    table methods (k + 1) "fib" [.int n] c st = (.ok sorry, st) := by
  refine table_call_pure { st with env := [("n", .int n)] } (m := Fib.«fib») rfl rfl ?_ rfl
  rw [Fib.Code.«fib_eq»]
  sorry
```

1. 返す値の `sorry` を、引数で表した値にする。仕様の関数は Lean で書く（例: `.int (fibSpec n)`、`.str (s ++ s)`、`.bool (leapSpec y)`）。
   引数の型はひな形が Int にしているが、Nat のほうが楽なら `(n : Nat)` と `.int n` に変えてよい。
2. 前提を足す。よく要るもの:
   - **モードと範囲**: Spinel モードでは Integer が int64 に収まらないと RangeError。`(hc : c.mode = .cruby ∨ ...)` や `(h : Fits c.mode (n * 4))`。
   - **深さ**: 再帰するなら `(hk : n + 1 ≤ k)` のように、入れ子の深さより `k` が大きいこと。
3. 証明を書く（次の節）。
4. `call_specs` で、メソッドの仕様に具体的な引数を入れて `CallSpecs` を示す。

```lean
theorem call_specs (m : IntMode) : CallSpecs m := by
  refine ⟨21, fun k hk st => ?_⟩
  have := fib_call m 20 (by cases m <;> simp) k (by omega) { mode := m, fuel := k } rfl st
  rw [h20] at this   -- fibSpec 20 = 6765
  exact this
```

呼び出しが複数あるなら `refine ⟨N, fun k hk => ⟨fun st => ?_, fun st => ?_⟩⟩`。
`table methods (k + 1)` の形の仕様を使うときは `obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩` で `k` をずらす。

## 3. 証明の書き方

### 本体を計算する

`rw [<Module>.Code.«f_eq»]` で、メソッドの本体が読める Lean のコード（`lean/SpinelSem/FromRuby/<Module>.lean` の `Code.«f»`）になる。
多くは次の `simp` で進む。

```lean
simp [rubym, Fib.Code.«fib», Fib.«fib», binop_int, lit_run h1, evalBinOp_sub h2]
```

- `rubym`: よく使う補題の集合（`SpinelSem/SimpAttr.lean`。中身は各段階の `*Lemmas.lean` が `attribute [rubym]` で足す）。
- 整数リテラル `lit_run (h : Fits c.mode n)`、四則 `evalBinOp_add`・`evalBinOp_sub`・`evalBinOp_mul`（`Fits` を渡す）、
  比較 `evalBinOp_lt`・`evalBinOp_eq`、`%` は `evalBinOp_mod_nat`。
- `Fits` は `fits_cruby`（CRuby モード）、`fits_of_nonneg (0 ≤ n) (n ≤ 9223372036854775807)`、`fits_of_or`。
- 条件分岐は `by_cases` で分けて `simp [h]`。`Int` と `Nat` の行き来は `omega`・`push_cast`。

### メソッドの呼び出し方で使う補題

| 本体 | 補題 | 例 |
|---|---|---|
| 値を返し、出力もヒープの書き換えもしない | `table_call_pure`（ローカル変数を書き換えるなら `table_call_pure'`） | `Specs/Fib.lean`・`Specs/Calendar.lean` |
| `return` で抜ける | `table_call_ret_pure` | `Specs/EarlyReturn.lean` |
| 例外で止まる | `table_call_error` | `Specs/Fib.lean` の `fib_call_overflow` |
| ほかのメソッドを呼ぶ | 呼ばれるメソッドの仕様を先に証明し、`simp [..., g_call]` に渡す | `Specs/Calendar.lean` の `common_year_call` |
| `puts`・`p` で出力する | `table_call`（本体の後の状態 `st2` を書いて示し、出力が増えた状態を結論にする）。`p` の1回分は `pM_int_run` など（`lean/SpinelSem/PLemmas.lean`） | `Specs/PTrace.lean` の `tri_call`（段階29） |

### 再帰

引数についての帰納法（`Nat.strongRecOn`）で、深さ `k` を一般にしたまま示す。例: `Specs/Fib.lean` の `fib_call`、`Specs/Gcd.lean` の `gcd_call`。

### ループ

| Ruby | 補題 | 例 |
|---|---|---|
| `while` / `until` | `whileM_inv_eq`（`generalize hW : whileM _ _ c _ = W` で取り出して当てる）・`whileM_of_inv` | `Specs/Collatz.lean`・`Specs/Prime.lean` |
| `begin ... end while` | `doWhileM_of_inv` | `lean/SpinelSem/DoWhileLemmas.lean` |
| 配列の `each` | `each_arr_inv` | `Specs/Stats.lean` |
| Range の `each` | `each_range_inv`（途中で止まる形は `each_range_stop`） | `Specs/Grades.lean` |
| Hash の `each` | `each_hash_inv` | `Specs/Tally.lean` |
| `each_with_index` | `each_with_index_arr_inv` | `Specs/IndexStats.lean` |

不変条件 `P`、ループを抜けたときの性質 `Q`、減っていく量 `μ` を決め、1 回分の本体を `simp` で計算して `P` が保たれることを示す。

## 4. トップレベルの文ごとの仕様（段階28）

トップレベルが `def` と `puts f(リテラル, ...)` だけでないプログラムでは、`--by-spec` が生成部分に次を作る（例: `tests/spinelean_add/steps.rb`、
埋めた例は `tests/spinelean_add/SpineleanSteps.hand.lean`）。

- **状態** `st0`・`st1`・…: トップレベルの文を i 個実行した後の状態（ローカル変数・出力の行・ヒープ）。意味論で計算したもの。
- **文の仕様** `Step<i> m`: i 番目の文を状態 `st<i-1>` で実行すると、値（か例外）と状態 `st<i>` になること（`TopStep`）。
- **呼び出しの仕様** `Call<i> m`: 文が `f(...)`・`x = f(...)`・`puts f(...)`（引数は変数・リテラル・配列やハッシュのリテラル）のとき、
  その呼び出しが返す値と呼び出しの後の状態（`TopCall`）。
- 自動で証明する定理:
  - メソッドを呼ばない文の `step<i>`（評価器で計算して `decide +kernel`。`topStep_of_eval`）
  - `step<i>_of_call : (∀ m, Call<i> m) → ∀ m, Step<i> m`（引数の評価と `puts`・代入は `rfl` で計算する）
  - `program_output_of_steps`: 残りの `Step<i>` から全体の出力 `ProgramOutput`（`program_output_of_top`）

手で書く部分のひな形は、メソッドの仕様（`<メソッド名>_call`）と、`call<i>`（`Call<i>` の証明）、`step<i>`（呼び出しの形でない文の
`Step<i>` の証明）と、それらをつないだ `program_output`。

```lean
/-- `y = big(5)` の呼び出しは、メソッドの仕様 `big_call` を状態 `st2` で使う。 -/
theorem call3 (m : IntMode) : Call3 m := by
  refine ⟨1, fun k hk => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  exact big_call 5 k _ (fits_of_nonneg (by omega) (by decide)) st2
```

- 呼び出しの引数に配列があると、引数の値は `.ref "Array" 0` のような番地になる。メソッドの仕様は、ヒープのその番地に何があるか
  （`st.heap[0]? = some (.arr ...)` など）を前提にして書き、状態 `st<i>` で使う（`st<i>` を `simp [st<i>]` で開くと前提が示せる）。
- 呼び出しが式の中に入れ子になった文（`puts f(x) + 1`、`s.push(2).push(3)` など）は、段階31 から呼び出しごとの仕様に分ける
  （下の「入れ子の呼び出し」）。それでも自動で出せない文（途中の部分式が例外で止まる文など）は、
  `refine ⟨N, fun k hk => ?_⟩` の後 `simp only [denote_puts, denoteArgs_cons, denoteArgs_nil, denote_binop, denote_call, denote_var, ...]`
  で文を計算し、途中の呼び出しにメソッドの仕様を使う。
- **軽い文は評価器で示してよい**: ひな形のコメントにある `cases m <;> exact topStep_of_eval (F := ...) (by decide +kernel) (by simp [Conv])`
  で `Step<i>` を示せる（呼び出しの形の文なら、`program_output` の `step<i>_of_call call<i>` をこの `step<i>` に置き換える）。
  重い呼び出し（`fib(30)` など）だけをメソッドの仕様から示せばよい。
- Proc を含む状態は評価器の結果と比べられないので、メソッドを呼ばない文でも評価器では示さない。段階31 から、そういう文は
  深さによらない計算として `rfl` で示す（`topStep_pure`）。

### オブジェクトのメソッド・`C.new`・ブロックつきの呼び出し（段階30）

段階30 から、次の形の文（とそれを `x = ...`・`puts ...` にしたもの。レシーバと引数は変数・リテラル・配列やハッシュのリテラル）も
呼び出しの形として扱い、`Call<i>` から `Step<i>` を自動で出す（例: `tests/spinelean_add/objects.rb`、埋めた例は
`tests/spinelean_add/SpineleanObjects.hand.lean`）。

| 文 | `Call<i>` で呼ぶメソッド（メソッド表の名前） | 引数 |
| --- | --- | --- |
| `obj.f(args)`（`obj` はユーザー定義のクラスのオブジェクト） | `C#f` | レシーバ :: 引数 |
| `C.new(args)` | `C#initialize` | 空のオブジェクト `.obj "C" []` :: 引数 |
| `f(args) { \|ps\| body }` | `f&`（`TopCallBlock`） | 引数 |
| `obj.f(args) { \|ps\| body }` | `C#f&`（`TopCallBlock`） | レシーバ :: 引数 |

- **クラスのメソッドの仕様**は、`table methods (k + 1) "C#f" (レシーバ :: 引数) c st = ...` の形で書く。
  値オブジェクトの読むだけのメソッドは `table_call_pure` に、レシーバを `selfKey` に入れた状態を渡し、
  `ivar_run_of "@x" rfl` でインスタンス変数を読む（`SpineleanObjects.hand.lean` の `point_sum`）。`attr_reader` は `dispatch_reader`、
  `C.new` は `C#initialize` の呼び出しを `show newObj (table methods (k + 1)) "C" args c st = _` と言い直して
  `newObj_of_body'` を使う（`point_new`）。中で別のメソッドを呼ぶメソッドは、深さを `k + 2` にする（`point_add`）。
  ヒープに置くクラス（`Stack` など）のレシーバは `.ref "C" 番地` で、メソッドはヒープを書き換える。
  仕様は「ヒープのその番地に何があるか」を前提にし、呼び出しの後のヒープも結論に書く。
- **ブロックつきの呼び出し**の `Call<i>`（`TopCallBlock`）は、呼び出した側のローカル変数を `frames` に積み、
  文脈の `blk` にブロックを入れて `f&` を呼んだ結果。`break` で抜けたときは `.error (.brkOut ...)` のような途中の形のまま書き、
  `frames` を戻す計算は `step<i>_of_call` が `rfl` で済ませる。高階の仕様（ブロックの仕様を仮定に取る形）は
  `Specs/SearchBreak.lean` の `each_below_run` や `Specs/Bag.lean` を参考にする。軽い呼び出しなら、深さを `k + 2` の形にして
  `cases m <;> rfl` で計算できることもある（`SpineleanObjects.hand.lean` の `call5`）。
- ブロックつきでだけ呼ぶトップレベルのメソッドには、ブロックなしのメソッドの仕様のひな形（`<メソッド名>_call`）を作らない。

### 入れ子の呼び出し（段階31）

呼び出しが式の中に入れ子になった文（例: `puts Point.new(1, 2).add(Point.new(3, 4)).sum`、`y = sq(3) + 1`、`puts sq(sq(2)) - y`、
`puts "#{sq(y)} and #{y}"`、`s.push(2).push(3)`、`puts inc.call(5)`）は、文の中の呼び出しを評価の順に並べ、j 番目の呼び出しの仕様
`Call<i>_<j>` を作る（例: `tests/spinelean_add/nested.rb`、埋めた例は `tests/spinelean_add/SpineleanNested.hand.lean`）。
`Step<i>` は `step<i>_of_calls : (∀ m, Call<i>_1 m) → … → ∀ m, Step<i> m` が自動で出す。手で書くのは `call<i>_<j>` だけで、
書き方は `Call<i>` と同じ（呼び出しの前の状態 `st<i-1>_<j>a` でメソッドの仕様を使う）。

- 呼び出しの間の計算（`+`・`==`・`puts`・`p`・文字列の式展開・配列のリテラル・代入・組み込みのメソッド `sum`・`to_s` など）は、
  値が決まった後の計算なので `rfl` で済ませる（`SpecSupport.lean` の `topStep_of_binop`・`topStep_of_puts`・`topStep_of_builtin` など）。
- Proc の `pr.call(args)` は、メソッド表の名前 `procCallName` を Proc を1つ目の引数にして呼ぶ仕様になる（`topStep_of_procCall`。
  証明は `ProcLemmas.lean` の補題を使う）。
- 同じメソッドを何度も呼ぶなら、`TopCall` の形の補題を1つ書いて使い回すと短い（`SpineleanNested.hand.lean` の `sq_top`）。
- 途中の部分式が例外で止まる文は自動では分けない（手で書く `step<i>`）。

### 組み込みのメソッドへのブロックつきの呼び出しと、`&` で Proc を渡す呼び出し（段階32）

例: `tests/spinelean_add/blocks.rb`、埋めた例は `tests/spinelean_add/SpineleanBlocks.hand.lean`。

- **組み込みのメソッドへのブロックつきの呼び出し**（`insertion_sort(c).each { |x| puts x }`・`pair(3).each { |v| puts v * 10 }`
  のように、配列・Range・Hash・整数の `each`・`map`・`select`・`times` などにブロックを渡す）は、レシーバと引数の中の呼び出しだけを
  `Call<i>_<j>` にする。組み込みのメソッドの計算（ブロックの本体の繰り返し）は、`step<i>_of_calls` の中で評価器を
  `decide +kernel` で計算して示す（`topStep_of_blockSend`）。ブロックの本体の中のメソッドの呼び出しも評価器が計算する
  （呼び出しごとには分けない）ので、本体で重いメソッドを呼ぶなら、本体を `def` に分けて `f(xs)` の形で呼ぶほうがよい。
  Proc を含む状態では評価器の結果と比べられないので、自動では分けない（手で書く `step<i>`）。
- **`&` で Proc を渡す呼び出し**（`apply_each([1, 2, 3], &inc)`。`&f` を受け取るメソッドに書いたブロック
  `apply_each([4, 5]) { |v| ... }` も、ブロックの Proc を作って渡すこの形）は、メソッド表の `f&proc` を、渡す Proc を
  1つ目の引数にして呼ぶ仕様 `Call<i>_<j>`（`TopCall`）になる（`topStep_of_callProc`）。`obj.f(args, &pr)` は `C#f&proc` を
  渡す Proc・レシーバ・引数の順で呼ぶ（`topStep_of_sendProc`）。ブロックの Proc を作る部分（`proc { ... }`）は深さによらない
  計算として `rfl` で済ませる。呼び出しの仕様の書き方は、受け取った Proc の呼び出しの仕様を仮定に取る形
  （`Specs/ClosureCounter.lean` の `apply_each_run`）。本体が繰り返しを含まない軽い呼び出しなら、深さを `k + 2` の形にして
  `cases m <;> exact ⟨2, fun k hk => ...; rfl⟩` で計算できる（`SpineleanBlocks.hand.lean` の `call4_1`）。
- `&` で Proc を渡してだけ呼ぶメソッドにも、ブロックなしのメソッドの仕様のひな形（`<メソッド名>_call`）を作らない。

## 5. ひな形が作れないとき

次のときは文ごとの仕様も作らず、全体の出力の主張だけを作る（`bin/spinelean add` が理由を出す。手で書く）。

- CRuby モードと Spinel モードで、全体の出力か途中の状態が違う（例: Spinel モードだけ例外で止まる）
- 定義（`def`・`class`）がトップレベルの文の間にある
- トップレベルの文が例外（`raise` されたもの）以外の形で止まる（例: `proc` の外まで出た `return`）

そのときは、トップレベルの文を `simp [runDenote_eq, denoteTop_defn, denoteTop_expr, ...]` で順に計算する（例: `Specs/Fib.lean` の
`fib_rb_spinel_overflow`）か、`decide +kernel` で済む小さい部分に分ける。
