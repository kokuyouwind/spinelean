# メソッドの仕様の書き方（BalasRuby）

BalasRuby の Ruby のファイルについて、`lean/SpinelSem/Specs/<Module>.lean` の「メソッドの仕様（ここから下は手で書き足す）」に
仕様の証明を書くための手引き（段階27。docs/decisions/2026-12-01-balas-call-specs.md）。

## 1. 全体の流れ

1. `bin/balas check FILE.rb` で BalasRuby として読めて、意味論で挙動が定まることを確かめる。
2. `bin/balas add FILE.rb Module` で定理の対象に登録する。
   - ファイル全体の出力の定理（`program_output`）は、意味論の評価器で計算して `decide +kernel` で自動で証明される。
   - 計算が重すぎると止まって `--by-spec` を案内される（段階26）。
3. 重いものは `bin/balas add FILE.rb Module --by-spec`。全体の出力の主張（`ProgramOutput`）だけができ、証明は手で書く。
   トップレベルが `def` と `puts f(リテラル, ...)` だけのプログラムなら、次の 2 つも自動でできる（段階27）。
   - **呼び出しの仕様** `CallSpecs`: トップレベルの呼び出し `f(...)` がそれぞれ、状態を変えずに意味論で計算した値を返すこと
   - **`program_output_of_calls`**: `CallSpecs` から全体の出力 `ProgramOutput` が出ること（自動で証明済み）
   さらに手で書く部分に、メソッドごとの仕様のひな形（`<メソッド名>_call`）と `call_specs`・`program_output` が `sorry` つきで入る。
4. `sorry` を埋める。`bin/balas specs` が `sorry` の残りと、手で書く定理がそろっているかを知らせる。
5. 埋めたら `bin/balas specs --update`（`lean/Checks.lean` に `#print axioms` を足す）と `make check`。

`sorry` が残っている間は `make check` が通らない（`scripts/check-proofs.sh` と `bin/balas specs`）。main には入れない。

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
simp [rubym, Fib.Code.«fib», Fib.«fib», binop_run, lit_run h1, evalBinOp_sub h2]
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

## 4. ひな形が作れないとき

次のときは `CallSpecs` とひな形を作らず、全体の出力の主張だけを作る（従来どおり手で書く）。

- トップレベルに `def` と `puts f(リテラル, ...)` 以外の文がある（変数の代入・ループ・クラス定義など）
- 呼び出しの引数がリテラル（整数・文字列・true/false/nil）でない
- 呼び出しが状態を変える（出力する・配列などのオブジェクトを作る）か、返す値がオブジェクトか Float
- Spinel モードで呼び出しが例外で止まる（CRuby モードの `CallSpecsCruby` だけ作り、`program_output_spinel` は手で書く）

そのときは、トップレベルの文を `simp [runDenote_eq, denoteTop_defn, denoteTop_expr, ...]` で順に計算する（例: `Specs/Fib.lean` の
`fib_rb_spinel_overflow`）か、`decide +kernel` で済む小さい部分に分ける。
