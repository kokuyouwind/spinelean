# メソッドの仕様の書き方（spinelean の Ruby）

[English](spinelean-spec-guide.en.md) | 日本語

spinelean の Ruby ファイルについて、`lean/SpinelSem/Specs/<Module>.lean` の「メソッドの仕様（ここから下は手で書き足す）」以下に仕様証明を書くための手引き（段階27・28。docs/decisions/2026-12-01-balas-call-specs.md・docs/decisions/2026-12-01-balas-top-steps.md）。

## 1. 全体の流れ

1. `bin/spinelean check FILE.rb` で、spinelean で読み込めて意味論の挙動が定まることを確かめる。
2. `bin/spinelean add FILE.rb Module` で定理の対象に登録する。
   - ファイル全体の出力定理（`program_output`）は、意味論の評価器で計算し、`run_output`（カーネルの計算）で自動証明される。
   - 計算が重すぎると停止し、`--by-spec` の利用が案内される。
3. 計算が重いプログラムには `bin/spinelean add FILE.rb Module --by-spec` を使う。全体の出力に関する主張（`ProgramOutput`）だけが生成され、証明は手動で書く。
   トップレベルが `def` と `puts f(リテラル, ...)` だけのプログラムなら、次の 2 つも自動で生成される。
   - 呼び出しの仕様 `CallSpecs`: トップレベルの各呼び出し `f(...)` が、状態を変えずに意味論の計算結果を返すこと
   - `program_output_of_calls`: `CallSpecs` から全体の出力 `ProgramOutput` が導かれること（自動証明済み）
   さらに手動で記述する領域へ、メソッドごとの仕様のひな形（`<メソッド名>_call`）と `call_specs`・`program_output` が `sorry` 付きで生成される。
   それ以外の構成（変数代入・配列・ループ・クラスなどを含む場合）では、トップレベルの文ごとの仕様が生成される（5 節）。
4. `sorry` を埋める。`bin/spinelean specs` で残っている `sorry` や、手動で書くべき定理がそろっているかを確認できる。
5. すべて埋めたら `bin/spinelean specs` と `make check` を実行する（公理の検査は `make check` 内の `proofs` が全定数に対して行う）。

`sorry` が残っている間は `make check` が通らない（`scripts/check-proofs.sh` と `bin/spinelean specs` で検出される）。その状態のまま main には入れない。

## 2. 何を書けばよいか

`CallSpecs` の形は次のとおり（fib.rb の例）。

```lean
def CallSpecs (m : IntMode) : Prop :=
  ∃ N, ∀ k, N ≤ k →
    (∀ st : St, table methods k "fib" [.int 20] { mode := m, fuel := k } st =
      (.ok (.int 6765), st))
```

- `table methods k f args c st` は、メソッド表 `methods` 上で `f(args)` を呼んだ結果を表す。`k` は呼び出しの入れ子深さの上限（fuel）。
- `(.ok v, st)` は、値 `v` を返し、状態（出力・ヒープ・ローカル変数）を変えないことを表す。
- 手動で書く作業は、これらの等式を引数について一般的なメソッド仕様から導くことである。具体的な値（`fib 20 = 6765`）を評価器で計算して示すと `decide` と同様に重くなるため、仕様は引数を変数にして書き、最後に具体的な値を代入する。

メソッド仕様のひな形は次のようになる（`sorry` は返す値と証明の 2 か所）。

```lean
theorem «fib_call» (n : Int) (k : Nat) (c : Ctx) (st : St) :
    table methods (k + 1) "fib" [.int n] c st = (.ok sorry, st) := by
  refine table_call_pure { st with env := [("n", .int n)] } (m := Fib.«fib») rfl rfl ?_ rfl
  rw [Fib.Code.«fib_eq»]
  sorry
```

1. 返す値の `sorry` を、引数で表した値に置き換える。仕様の関数は Lean で書く（例: `.int (fibSpec n)`、`.str (s ++ s)`、`.bool (leapSpec y)`）。引数の型はひな形では Int になっているが、Nat のほうが扱いやすければ `(n : Nat)` と `.int n` に変えてよい。
2. 前提を追加する。よく必要になるのは次の 2 点。
   - モードと範囲: Spinel モードでは Integer が int64 に収まらないと RangeError になる。`(hc : c.mode = .cruby ∨ ...)` や `(h : Fits c.mode (n * 4))` を置く。
   - 深さ: 再帰する場合は `(hk : n + 1 ≤ k)` のように、入れ子の深さより `k` が大きい前提を置く。
3. 証明を書く（次の節）。
4. `call_specs` 内で、メソッド仕様に具体的な引数を当てて `CallSpecs` を示す。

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

`rw [<Module>.Code.«f_eq»]` を使うと、メソッド本体が読める形の Lean コード（`lean/SpinelSem/FromRuby/<Module>.lean` の `Code.«f»`）へ展開される。多くは次の `simp` で進められる。

```lean
simp [rubym, Fib.Code.«fib», Fib.«fib», binop_int, lit_run h1, evalBinOp_sub h2]
```

- `rubym`: よく使う補題の集合（`SpinelSem/SimpAttr.lean`。各段階の `*Lemmas.lean` が `attribute [rubym]` で追加する）。
- 整数リテラルは `lit_run (h : Fits c.mode n)`、四則演算は `evalBinOp_add`・`evalBinOp_sub`・`evalBinOp_mul`（`Fits` を渡す）、比較は `evalBinOp_lt`・`evalBinOp_eq`、`%` は `evalBinOp_mod_nat` を使う。
- `Fits` には `fits_cruby`（CRuby モード）、`fits_of_nonneg (0 ≤ n) (n ≤ 9223372036854775807)`、`fits_of_or` を使う。
- 条件分岐は `by_cases` で場合分けし `simp [h]` で進める。`Int` と `Nat` の変換は `omega`・`push_cast` を使う。
- インスタンス変数を書き換えてから `true` などを返す本体（`let _ ← ivarSet ...; pure (.bool true)`）は、`simp` が `(fun _ => .bool true) <$> ivarSet ...` に直して止まる。`simp` に `map_run` を渡すと、実行の形に戻って進む。
- 状態を `{ st with env := [...], heap := ... }` と書いて2つ目のフィールドを改行したら、最初のフィールド（`env`）と同じ列か、それより右から書く。
  左にずらすと Lean の構造体の書き方の決まりに外れ、`unexpected identifier; expected '}'` になる（中身が文字列かどうかは関係ない）。
  `{ st with` の直後で改行してフィールドをそろえるか、`St.mk env out heap frames` と書けば避けられる。

ブロックの本体のような大きい式を `simp only` で書き換えると、`lake build` がその定理だけで何分もかかることがある。`simp only [...]` を
`simp -implicitDefEqProofs only [...]` にすると、カーネルの検査が軽くなる（docs/decisions/2026-12-23-builtin-table-keys.md）。

### メソッドの呼び出し方で使う補題

| 本体 | 補題 | 例 |
|---|---|---|
| 値を返し、出力もヒープ書き換えもしない | `table_call_pure`（ローカル変数を書き換える場合は `table_call_pure'`） | `Specs/Fib.lean`・`Specs/Calendar.lean` |
| `return` で抜ける | `table_call_ret_pure` | `Specs/EarlyReturn.lean` |
| 例外で止まる | `table_call_error` | `Specs/Fib.lean` の `fib_call_overflow` |
| 他のメソッドを呼ぶ | 呼ばれるメソッドの仕様を先に証明し、`simp [..., g_call]` に渡す | `Specs/Calendar.lean` の `common_year_call` |
| `puts`・`p` で出力する | `table_call`（本体実行後の状態 `st2` を書いて示し、出力が増えた状態を結論にする）。`p` の1回分は `pM_int_run` など（`lean/SpinelSem/PLemmas.lean`） | `Specs/PTrace.lean` の `tri_call` |
| 引数の配列をその場で書き換える（ヒープを書き換える） | `table_call`（呼んだあとの状態を `∃ st'` で書き、ヒープの変化は `st'.heap = st.heap.set a (.arr (ints ys))` の形で結論にする。配列は `arrGet st.heap a = some (ints xs)` を前提にする。while の不変条件にも「`i` 回まわったあとのヒープ」を同じ形で書く） | spinelean-examples の [lib/array_mutate.rb](https://github.com/kokuyouwind/spinelean-examples/blob/main/lib/array_mutate.rb)・[Proofs/Specs/ArrayMutate.lean](https://github.com/kokuyouwind/spinelean-examples/blob/main/Proofs/Specs/ArrayMutate.lean) の `double_all_call` |
| ヒープに置いたオブジェクトのインスタンス変数・Struct のメンバーを書き換える | `table_call`（呼んだあとの状態を `∃ st'` で書き、オブジェクトは `fieldsGet st.heap r = some fs` とフィールドの値で表す）。`@x` の読み書きは `ivarO_ref`・`ivarSetO_ref`、Struct の `x`・`self.x =` は `struct_reader_call`・`struct_writer_call`、`obj.m(...)` は `dispatch_ref` で呼ばれるメソッドの仕様につなぐ | `Specs/Stack.lean`・`Specs/StructVec.lean`、spinelean-examples の [Proofs/Specs/Account.lean](https://github.com/kokuyouwind/spinelean-examples/blob/main/Proofs/Specs/Account.lean)（2つの口座の間の送金 `transfer_call`）・[Proofs/Specs/Interval.lean](https://github.com/kokuyouwind/spinelean-examples/blob/main/Proofs/Specs/Interval.lean) |

### 再帰

引数についての帰納法（`Nat.strongRecOn`）を用い、深さ `k` を一般のまま示す。例: `Specs/Fib.lean` の `fib_call`、`Specs/Gcd.lean` の `gcd_call`。

### ループ

| Ruby | 補題 | 例 |
|---|---|---|
| `while` / `until` | `whileM_inv_eq`（`generalize hW : whileM _ _ c _ = W` で取り出して適用する）・`whileM_of_inv` | `Specs/Collatz.lean`・`Specs/Prime.lean` |
| `begin ... end while` | `doWhileM_of_inv` | `lean/SpinelSem/DoWhileLemmas.lean` |
| 配列の `each` | `each_arr_inv` | `Specs/Stats.lean` |
| Range の `each` | `each_range_inv`（途中で止まる場合は `each_range_stop`） | `Specs/Grades.lean` |
| Hash の `each` | `each_hash_inv` | `Specs/Tally.lean` |
| `each_with_index` | `each_with_index_arr_inv` | `Specs/IndexStats.lean` |

不変条件 `P`、ループ終了時の性質 `Q`、減少する量 `μ` を決め、1 回分の本体を `simp` で計算して `P` が保たれることを示す。

## 4. トップレベルの文ごとの仕様

トップレベルが `def` と `puts f(リテラル, ...)` だけでないプログラムでは、`--by-spec` が生成領域に次を書き出す（例: `tests/spinelean_add/steps.rb`、証明を埋めた例は `tests/spinelean_add/SpineleanSteps.hand.lean`）。

- 状態 `st0`・`st1`・…: トップレベルの文を i 個実行した後の状態（ローカル変数・出力行・ヒープ）。意味論で計算したもの。
- 文の仕様 `Step<i> m`: i 番目の文を状態 `st<i-1>` で実行すると、値（または例外）と状態 `st<i>` になること（`TopStep`）。
- 呼び出しの仕様 `Call<i> m`: 文が `f(...)`・`x = f(...)`・`puts f(...)`（引数は変数・リテラル・配列やハッシュのリテラル）のとき、その呼び出しが返す値と呼び出し後の状態（`TopCall`）。
- 自動証明される定理は次の 3 つ。
  - メソッドを呼ばない文の `step<i>`（評価器で計算して `decide +kernel` で証明。`topStep_of_eval`）
  - `step<i>_of_call : (∀ m, Call<i> m) → ∀ m, Step<i> m`（引数の評価と `puts`・代入は `rfl` で計算する）
  - `program_output_of_steps`: 残りの `Step<i>` から全体の出力 `ProgramOutput` を導く定理（`program_output_of_top`）

手動で書く部分のひな形には、メソッド仕様（`<メソッド名>_call`）、`call<i>`（`Call<i>` の証明）、`step<i>`（呼び出しの形でない文の `Step<i>` の証明）、およびそれらをつないだ `program_output` が生成される。

```lean
/-- `y = big(5)` の呼び出しは、メソッドの仕様 `big_call` を状態 `st2` で使う。 -/
theorem call3 (m : IntMode) : Call3 m := by
  refine ⟨1, fun k hk => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  exact big_call 5 k _ (fits_of_nonneg (by omega) (by decide)) st2
```

- 呼び出しの引数に配列がある場合、引数の値は `.ref "Array" 0` のような番地になる。メソッド仕様はヒープのその番地に何が入っているか（`st.heap[0]? = some (.arr ...)` など）を前提に書き、状態 `st<i>` で適用する（`st<i>` を `simp [st<i>]` で展開すると前提を示せる）。
- 呼び出しが式の中に入れ子になった文（`puts f(x) + 1`、`s.push(2).push(3)` など）は、段階31 から呼び出しごとの仕様に分ける（下の「入れ子の呼び出し」）。それでも自動分割できない文（途中の部分式が例外で止まる文など）は、`refine ⟨N, fun k hk => ?_⟩` のあと `simp only [denote_puts, denoteArgs_cons, denoteArgs_nil, denote_binop, denote_call, denote_var, ...]` で文を展開し、途中の呼び出しにメソッド仕様を適用する。
- 軽い文は評価器で示してよい。ひな形のコメントにある `cases m <;> exact topStep_of_eval (F := ...) (by decide +kernel) (by simp [Conv])` を使って `Step<i>` を示せる（呼び出しの文なら、`program_output` 内の `step<i>_of_call call<i>` をこの `step<i>` に置き換える）。重い呼び出し（`fib(30)` など）だけをメソッド仕様から示せばよい。
- Proc を含む状態は評価器の結果と直接比べられないため、メソッドを呼ばない文でも評価器では示さない。段階31 から、こうした文は深さによらない計算として `rfl` で示す（`topStep_pure`）。

### オブジェクトのメソッド・`C.new`・ブロックつきの呼び出し

段階30 から、次の文（およびそれらを `x = ...`・`puts ...` にしたもの。レシーバと引数は変数・リテラル・配列やハッシュのリテラル）も呼び出しとして扱い、`Call<i>` から `Step<i>` を自動で導く（例: `tests/spinelean_add/objects.rb`、証明を埋めた例は `tests/spinelean_add/SpineleanObjects.hand.lean`）。

| 文 | `Call<i>` で呼ぶメソッド（メソッド表の名前） | 引数 |
| --- | --- | --- |
| `obj.f(args)`（`obj` はユーザー定義クラスのオブジェクト） | `C#f` | レシーバ :: 引数 |
| `C.new(args)` | `C#initialize` | 空のオブジェクト `.obj "C" []` :: 引数 |
| `f(args) { \|ps\| body }` | `f&`（`TopCallBlock`） | 引数 |
| `obj.f(args) { \|ps\| body }` | `C#f&`（`TopCallBlock`） | レシーバ :: 引数 |

- クラスのメソッド仕様は、`table methods (k + 1) "C#f" (レシーバ :: 引数) c st = ...` の形で書く。値オブジェクトの読み取り専用メソッドでは、`table_call_pure` にレシーバを `selfKey` へ入れた状態を渡し、`ivar_run_of "@x" rfl` でインスタンス変数を読む（`SpineleanObjects.hand.lean` の `point_sum`）。`attr_reader` には `dispatch_reader` を使い、`C.new` は `C#initialize` の呼び出しを `show newObj (table methods (k + 1)) "C" args c st = _` と言い換えて `newObj_of_body'` を使う（`point_new`）。内部で別のメソッドを呼ぶメソッドは、深さを `k + 2` にする（`point_add`）。ヒープに置くクラス（`Stack` など）のレシーバは `.ref "C" 番地` となり、メソッドがヒープを書き換える。仕様では「ヒープのその番地に何があるか」を前提にし、呼び出し後のヒープも結論に含める。
- ブロック付き呼び出しの `Call<i>`（`TopCallBlock`）は、呼び出し元のローカル変数を `frames` に積み、文脈の `blk` にブロックを入れて `f&` を呼んだ結果を表す。`break` で抜けたときは `.error (.brkOut ...)` のような途中形式のまま書き、`frames` を戻す計算は `step<i>_of_call` が `rfl` で処理する。高階の仕様（ブロックの仕様を仮定に取る形）は `Specs/SearchBreak.lean` の `each_below_run` や `Specs/Bag.lean` を参考にする。軽い呼び出しであれば、深さを `k + 2` にして `cases m <;> rfl` で計算できることもある（`SpineleanObjects.hand.lean` の `call5`）。
- ブロック付きでしか呼ばれないトップレベルメソッドには、ブロックなしの仕様ひな形（`<メソッド名>_call`）を作らない。

### 入れ子の呼び出し

呼び出しが式の中に入れ子になった文（例: `puts Point.new(1, 2).add(Point.new(3, 4)).sum`、`y = sq(3) + 1`、`puts sq(sq(2)) - y`、`puts "#{sq(y)} and #{y}"`、`s.push(2).push(3)`、`puts inc.call(5)`）では、文中の呼び出しを評価順に並べ、j 番目の呼び出し仕様 `Call<i>_<j>` を生成する（例: `tests/spinelean_add/nested.rb`、証明を埋めた例は `tests/spinelean_add/SpineleanNested.hand.lean`）。
`Step<i>` は `step<i>_of_calls : (∀ m, Call<i>_1 m) → … → ∀ m, Step<i> m` が自動で導く。手動で書くのは `call<i>_<j>` だけで、書き方は `Call<i>` と同じ（呼び出し前の状態 `st<i-1>_<j>a` でメソッド仕様を適用する）。

- 呼び出しの間の計算（`+`・`==`・`puts`・`p`・文字列の式展開・配列リテラル・代入・組み込みメソッドの `sum`・`to_s` など）は、値が確定した後の計算なので `rfl` で処理する（`SpecSupport.lean` の `topStep_of_binop`・`topStep_of_puts`・`topStep_of_builtin` など）。
- Proc の `pr.call(args)` は、Proc を1つ目の引数にしてメソッド表の `procCallName` を呼ぶ仕様になる（`topStep_of_procCall`。証明には `ProcLemmas.lean` の補題を使う）。
- 同じメソッドを何度も呼ぶ場合は、`TopCall` 形式の補題を1つ書いて使い回すと短く書ける（`SpineleanNested.hand.lean` の `sq_top`）。
- 途中の部分式が例外で止まる文は自動分割されない（`step<i>` を手動で書く）。

### 組み込みのメソッドへのブロックつきの呼び出しと、`&` で Proc を渡す呼び出し

例: `tests/spinelean_add/blocks.rb`、証明を埋めた例は `tests/spinelean_add/SpineleanBlocks.hand.lean`。

- 組み込みメソッドへのブロック付き呼び出し（`insertion_sort(c).each { |x| puts x }`・`pair(3).each { |v| puts v * 10 }` のように、配列・Range・Hash・整数の `each`・`map`・`select`・`times` などにブロックを渡す呼び出し）では、レシーバと引数に含まれる呼び出しだけを `Call<i>_<j>` にする。組み込みメソッド自体の計算（ブロック本体の繰り返し）は、`step<i>_of_calls` 内で評価器を `decide +kernel` で計算して示す（`topStep_of_blockSend`）。ブロック本体の中のメソッド呼び出しも評価器で計算される（呼び出しごとには分割しない）ため、本体で重いメソッドを呼ぶ場合は、本体を `def` に切り出して `f(xs)` として呼ぶほうがよい。Proc を含む状態は評価器の結果と比べられないため自動分割されず、`step<i>` を手動で書く。
- `&` で Proc を渡す呼び出し（`apply_each([1, 2, 3], &inc)`。`&f` を受け取るメソッドにブロックを書いた `apply_each([4, 5]) { |v| ... }` も、ブロックから Proc を作って渡す同じ扱い）は、渡す Proc を1つ目の引数にしてメソッド表の `f&proc` を呼ぶ仕様 `Call<i>_<j>`（`TopCall`）になる（`topStep_of_callProc`）。`obj.f(args, &pr)` は渡す Proc・レシーバ・引数の順で `C#f&proc` を呼ぶ（`topStep_of_sendProc`）。ブロックの Proc を作る部分（`proc { ... }`）は深さによらない計算として `rfl` で処理する。呼び出し仕様は、受け取った Proc の呼び出し仕様を仮定に取る形で書く（`Specs/ClosureCounter.lean` の `apply_each_run`）。本体に繰り返しがない軽い呼び出しなら、深さを `k + 2` にして `cases m <;> exact ⟨2, fun k hk => ...; rfl⟩` で計算できる（`SpineleanBlocks.hand.lean` の `call4_1`）。
- `&` で Proc を渡してしか呼ばれないメソッドにも、ブロックなしの仕様ひな形（`<メソッド名>_call`）を作らない。

### 任意の引数（`ARGV`）で起動したとき

`ARGV` を使うプログラムの `program_output` は、引数なしで起動したときの出力しか言わない。引数を渡したときの出力も証明するには、`--argv` をつけて登録する（`bin/spinelean add FILE.rb Module --argv`）。
プログラム全体は引数の列を受け取る関数 `<Module>.programWith args` になり、次のひな形ができる（例: `Specs/ArgvTotal.lean`・`Specs/ArgvCommand.lean`、いちばん短い例は `tests/spinelean_add/SpineleanArgv.hand.lean`）。

- `ArgsOk m args`: 引数の列についての前提。Spinel モードで、読んだ整数が int64 に収まることなど。要らなければ `True`。
- `argsOutput m args`: 引数の列から決まる全体の結果。Ruby のコードを見なくても読める形で書く。
- `program_output_args`: 任意の引数での全体の出力。`program_output_of_top` のあと、`denote_argvSet_seq` で `ARGV` を置く文を進め、`ARGV` の参照は `denote_argv`、`ARGV.size` などは `denote_argv_send` で計算する（`lean/SpinelSem/ArgvLemmas.lean`）。`frozen?` か FrozenError を書いたプログラムでは、引数が凍結した String としてヒープに置かれるので、代わりに `denote_argvSetF_seq` と `argvHeapF_*` を使う（例は `Specs/ArgvShout.lean`）。
- `args_ok_examples`: 引数なしと、Ruby のファイルの先頭の `# argv: 3 -x` の行に書いた引数が、前提を満たすこと。行を変えたら、`bin/spinelean specs` が知らせる主張に合わせる。

`puts total(ARGV)` のように `ARGV` をメソッドに渡す書き方にすると、メソッドの仕様（どんな文字列の配列でも成り立つ）をそのまま使える。

### 任意の標準入力・環境変数・時差・乱数・時計・処理系の名前で起動したとき

標準入力（`gets`・`$stdin` など）か `ENV` か、ローカル時間の Time（`Time.new(2024, 1, 1)`・`Time.at(0).hour` など）か、値で結果が変わりうる乱数（`rand(6)`・`xs.shuffle` など）か、いまの時刻（`Time.now`・`Process.clock_gettime`）か、処理系を知らせる定数（`RUBY_ENGINE`・`RUBY_VERSION` など）を使うプログラムは、`--input` をつけて登録する（`bin/spinelean add FILE.rb Module --input`）。`ARGV` も使うプログラムもこちらを使う。
プログラム全体は `<Module>.programWith input` になる。`input` は `args`・`stdin`・`env`・`zone`・`random`・`clock`・`ruby` を持つ `ProgramInput`（`lean/SpinelSem/Input.lean`）。
例: `Specs/StdinStripComments.lean`（標準入力）・`Specs/EnvGreeting.lean`（環境変数）・`Specs/TimeZoneDays.lean`（時差）・`Specs/RandomDeal.lean`（乱数）・`Specs/ClockMonthEnd.lean`（時計）・`Specs/WorkerKind.lean`（処理系の名前）、いちばん短い例は `tests/spinelean_add/SpineleanInput.hand.lean`。

- `InputOk m i`: 入力についての前提。`gets` は引数があるとファイルを読むので、`gets` を使うプログラムでは `i.args = []` を入れる。
- `inputOutput m i`: 入力から決まる全体の結果。標準入力の行は `inputLines i.stdin`、環境変数の値は `envGet i.env "NAME"` で書ける。
- `program_output_input`: 任意の入力での全体の出力。標準入力の行を置く文は `denote_strsSet_seq`、環境変数を置く文は `denote_envSet_seq` で進める。`ENV["A"]`・`ENV.key?("A")`・`ENV.fetch("A", v)` は `denote_const_hash` のあと `env_get_run`・`env_key_run`・`env_fetch_run` で計算する（`lean/SpinelSem/InputLemmas.lean`）。
- `input_ok_examples`: 入力なしと、Ruby のファイルの先頭の `# input: {"stdin": "a\n", "env": {"A": "1"}}` の行に書いた入力が、前提を満たすこと。

`gets` は生成物では `STDIN`（まだ読んでいない行の配列）の `shift` になる。`while (line = gets)` の仕様は、残りの行の並びについての帰納法で示す（`Specs/StdinStripComments.lean`）。
`while (c = $stdin.getc)` の仕様は、残りの文字の並びについての帰納法で示す（`Specs/StdinStripCr.lean`）。

`i.zone` は、動かす環境の時差（UTC からの秒の差。日本なら 32400）。差分テストで渡すには、Ruby のファイルの先頭に `# input: {"zone": 32400}` と書く。
時差はプログラムの間ずっと同じとみなすので、夏時間のある地域で動かすプログラムについては、定理は何も言わない。
時差によらない計算だけで足りるなら、`Time.utc(…)` か、時差を書いた `Time.new(…, "+09:00")` を使うと、この前提は要らない。

`i.random` は、乱数を作る 0 以上の整数の列。値を1つ作るたびに先頭から取り出し、`rand(n)` は n で割った余り、`rand` は 2^53 で割った余りを 2^53 で割った小数、
要素 n 個の `shuffle` は n - 1 個の整数で決まる並べ替えになる。列が足りなくなると対象外で止まる。`Random.new(42)` のように種を渡しても、値は決まらない
（列を作る方法が CRuby と Spinel で違う）が、同じ種から同じ順に取り出せば同じ値になる。
どの乱数でも成り立つことを言うには、出うる値のすべての組を `InputOk` に並べる。4枚のカードの混ぜ方なら `a < 4`・`b < 3`・`c < 2` の 24 組（`Specs/RandomDeal.lean`）。
差分テストでは、`# input: {"random": [2, 1, 1]}` の列は意味論にだけ渡り、CRuby と Spinel は本物の乱数で動く。出力が乱数の値によらないプログラムにする。

`i.clock` は、時計を読むたびに先頭から取り出すナノ秒の列。`Time.now` は 1970年からのナノ秒、`Process.clock_gettime` は単位を直す前のナノ秒として読む。
列は小さい順とは限らないので、時計が戻らないことを使う定理では、それを `InputOk` に書く。`# input: {"clock": [1798761600000000000]}` の列も、意味論にだけ渡る。

`i.ruby` は、`RUBY_ENGINE`・`RUBY_VERSION`・`RUBY_PLATFORM`・`RUBY_DESCRIPTION`・`RUBY_ENGINE_VERSION`・`RUBY_PATCHLEVEL`・`RUBY_RELEASE_DATE`・`RUBY_COPYRIGHT`・`RUBY_REVISION` の順に並ぶ文字列の列。
使う定数の値が列になければ対象外で止まるので、`InputOk` に列の長さの前提を書く。何も渡さないときの `program` は `["ruby", "4.0.4"]` を渡したもの。
差分テストは、CRuby モードと Spinel モードにそれぞれの本物の値を渡す。`# input: {"ruby": ["jruby", "3.4.0"]}` の列は、証明の例にだけ使う（CRuby と Spinel では動かせないので、差分テストは比べない）。

## 5. ひな形が作れないとき

次のいずれかに当てはまるときは文ごとの仕様も作られず、全体の出力に関する主張だけが生成される（`bin/spinelean add` が理由を表示するので、証明は手動で書く）。

- CRuby モードと Spinel モードで、全体の出力または途中の状態が異なる（例: Spinel モードだけ例外で止まる）
- 定義（`def`・`class`）がトップレベルの文の間に挟まっている
- トップレベルの文が例外（`raise` されたもの）以外の理由で止まる（例: `proc` の外まで抜けた `return`）

その場合は、トップレベルの文を `simp [runDenote_eq, denoteTop_defn, denoteTop_expr, ...]` で順に計算する（例: `Specs/Fib.lean` の `fib_rb_spinel_overflow`）か、`decide +kernel` で処理できる小さい部分に分けて証明する。
