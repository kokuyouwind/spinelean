import SpinelSem.SpecSupport
import SpinelSem.FromRuby.Fib
import SpinelSem.StringLemmas
import SpinelSem.RubyExamples
import SpinelSem.GenExamples

/-!
# tests/programs/fib.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の主張（`ProgramOutput`）だけを作り、証明は手で書く。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`Fib.Code.<メソッド名>`）と、
それが評価器と一致すること（`Fib.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/Fib.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.Fib

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/fib.rb 全体の出力**（CRuby モードと Spinel モードで同じ）の主張。
評価器で計算すると重いので（harness/targets.txt の `output-by-spec`）、証明（`program_output : ProgramOutput`）は
下の「メソッドの仕様（ここから下は手で書き足す）」でメソッドの仕様から書く。 -/
def ProgramOutput : Prop :=
  ∀ m : IntMode, ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel Fib.program =
    { stdout := "6765\n", error := none }

/-- トップレベルの呼び出しの時点のメソッド表（後に定義したものが先頭）。 -/
abbrev methods : Methods := [Fib.«fib»]

/-- **トップレベルの呼び出しの仕様**（CRuby モードと Spinel モードで同じ）: `fib(20)` がそれぞれ、状態を変えずに次の値を返すこと
（値は意味論で計算したもの）。メソッドの仕様から示す。`N` は呼び出しの入れ子の深さより大きければよい。 -/
def CallSpecs (m : IntMode) : Prop :=
  ∃ N, ∀ k, N ≤ k →
    (∀ st : St, table methods k "fib" [.int 20] { mode := m, fuel := k } st =
      (.ok (.int 6765), st))

/-- **呼び出しの仕様から tests/programs/fib.rb 全体の出力が出る**（自動で証明した。手で書くのは `CallSpecs` の証明だけ）。 -/
theorem program_output_of_calls (h : ∀ m, CallSpecs m) : ProgramOutput := by
  intro m
  obtain ⟨N, hN⟩ := h m
  refine callsProgramE_correct m [Fib.«fib»]
    [("fib", [.int 20])]
    [.int 6765] ⟨N, fun k hk => ?_⟩
  obtain h1 := hN k hk
  exact .cons ⟨_, fun _ _ => by cases m <;> rfl, h1⟩ <|
    .nil

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

open SpinelSem.FromRuby
open SpinelSem.DSL.Examples (fibSpec fibSpec_mono fibSpec_92 fibSpec_93)

/-! ## gcd.rb -/

theorem fib_call (m : IntMode) (n : Nat) (hn : m = .cruby ∨ n ≤ 92) (k : Nat) (hk : n + 1 ≤ k)
    (c : Ctx) (hc : c.mode = m) (st : St) :
    table [Fib.fib] k "fib" [.int n] c st = (.ok (.int (fibSpec n)), st) := by
  induction n using Nat.strongRecOn generalizing k st with
  | ind n ih =>
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hf : ∀ z : Int, 0 ≤ z → z ≤ 9223372036854775807 → Fits c.mode z := fun z h0 h1 => fits_of_nonneg h0 h1
  have hp : Fib.fib.params = ["n"] := rfl
  refine table_call_pure { st with env := [("n", .int n)] } (m := Fib.fib) rfl rfl ?_ rfl
  rw [Fib.Code.fib_eq]
  simp only [Fib.Code.fib, hp, RubyM.bind_run, var_run, Env.lookup, List.zip, List.zipWith, List.lookup,
    bindO_ok, lit_run (hf 2 (by omega) (by omega)), binop_r_int, strDeref_int, strDeref_str, strDeref_nil, strDeref_bool, strDeref_float, strDeref_sym, evalBinOp_lt,
    liftE_ok, truthy_bool, beq_self_eq_true]
  by_cases h2 : n < 2
  · have : fibSpec n = n := by
      rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl <;> rfl
    have h2' : (n : Int) < 2 := by omega
    simp [h2', var_run, Env.lookup, this]
  · obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 := ⟨n - 2, by omega⟩
    have hj1 : fibSpec (j + 1) ≤ fibSpec (j + 2) := fibSpec_mono (by omega)
    have hj0 : fibSpec j ≤ fibSpec (j + 2) := fibSpec_mono (by omega)
    have hfit : m = .cruby ∨ (fibSpec (j + 2) : Int) ≤ 9223372036854775807 := by
      rcases hn with h | h
      · exact .inl h
      · have := fibSpec_mono h; rw [fibSpec_92] at this; exact .inr (by omega)
    have hsum : Fits c.mode ((fibSpec (j + 1) : Int) + (fibSpec j : Int)) := by
      rw [hc]
      rcases hfit with h | h
      · subst h; exact fits_cruby _
      · have : fibSpec (j + 2) = fibSpec j + fibSpec (j + 1) := rfl
        exact fits_of_nonneg (by omega) (by omega)
    have e1 : ((j + 2 : Nat) : Int) - 1 = ((j + 1 : Nat) : Int) := by omega
    have e2 : ((j + 2 : Nat) : Int) - 2 = ((j : Nat) : Int) := by omega
    have ih1 := ih (j + 1) (by omega) (by rcases hn with h | h; exact .inl h; exact .inr (by omega)) k (by omega)
    have ih0 := ih j (by omega) (by rcases hn with h | h; exact .inl h; exact .inr (by omega)) k (by omega)
    simp only [show ¬ ((j + 2 : Nat) : Int) < 2 by omega, decide_false, Bool.false_eq_true, ite_false,
      RubyM.bind_run, var_run, Env.lookup, List.lookup, beq_self_eq_true, bindO_ok,
      lit_run (hf 1 (by omega) (by omega)), lit_run (hf 2 (by omega) (by omega)), binop_int, binop_r_int, strDeref_int, strDeref_str, strDeref_nil, strDeref_bool, strDeref_float, strDeref_sym,
      evalBinOp_sub (fits_of_or (by rw [hc]; rcases hn with h | h; exact .inl h; exact .inr (by omega)) :
        Fits c.mode (((j + 2 : Nat) : Int) - 1)),
      evalBinOp_sub (fits_of_or (by rw [hc]; rcases hn with h | h; exact .inl h; exact .inr (by omega)) :
        Fits c.mode (((j + 2 : Nat) : Int) - 2)),
      liftE_ok, e1, e2, ih1, ih0, evalBinOp_add hsum]
    have : fibSpec (j + 2) = fibSpec j + fibSpec (j + 1) := rfl
    rw [this]; push_cast; rw [Int.add_comm]

/-- 両辺が int64 に収まり、和が int64 の最大値を越える足し算は、Spinel モードで RangeError。 -/
theorem evalBinOp_add_overflow {a b : Int} (ha : inInt64 a = true) (hb : inInt64 b = true) (h : int64Max < a + b) :
    evalBinOp .spinel .add (.int a) (.int b) = .error (.exc "RangeError" s!"integer overflow in {"+"}") := by
  simp only [evalBinOp, intBinOp]
  rw [checkArgs_spinel]
  simp only [List.all_cons, List.all_nil, ha, hb, Bool.and_true, ite_true]
  exact check_spinel_overflow h "+"

/-- fib(n) の呼び出しは、Spinel モードで 93 ≤ n（≤ int64 の最大値）なら RangeError で止まる（出力はしない）。 -/
theorem fib_call_overflow (d : Nat) (h2 : ((93 + d : Nat) : Int) ≤ int64Max) (k : Nat) (hk : 93 + d + 1 ≤ k)
    (c : Ctx) (hc : c.mode = .spinel) (st : St) :
    ∃ st', table [Fib.fib] k "fib" [.int (93 + d : Nat)] c st =
      (.error (.exc "RangeError" s!"integer overflow in {"+"}"), st') ∧ st'.out = st.out := by
  have hmax : int64Max = 9223372036854775807 := rfl
  induction d generalizing k st with
  | zero => ?_
  | succ d ih => ?_
  all_goals
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  all_goals
    have hp : Fib.fib.params = ["n"] := rfl
    have hfs : ∀ z : Int, 0 ≤ z → z ≤ 9223372036854775807 → Fits c.mode z := fun z h0 h1 => fits_of_nonneg h0 h1
    have hbase : ∀ st0 : St, denote (table [Fib.fib] k) Fib.fib.body c st0 =
        Fib.Code.fib (table [Fib.fib] k) c st0 := fun _ => by rw [Fib.Code.fib_eq]
  · have e1 : ((93 + 0 : Nat) : Int) - 1 = ((92 : Nat) : Int) := by omega
    have e2 : ((93 + 0 : Nat) : Int) - 2 = ((91 : Nat) : Int) := by omega
    have h92 := fib_call .spinel 92 (.inr (by omega)) k (by omega) c hc
    have h91 := fib_call .spinel 91 (.inr (by omega)) k (by omega) c hc
    have hov : int64Max < (fibSpec 92 : Int) + (fibSpec 91 : Int) := by
      have : fibSpec 93 = fibSpec 91 + fibSpec 92 := rfl
      rw [fibSpec_92] at this ⊢
      have h93 : fibSpec 93 = 12200160415121876738 := by rw [fibSpec_93]
      omega
    refine ⟨_, table_call_error (m := Fib.fib) (e := .exc "RangeError" s!"integer overflow in {"+"}")
      (st2 := { st with env := [("n", .int ((93 + 0 : Nat) : Int))] }) rfl rfl ?_, rfl⟩
    rw [hbase]
    simp only [Fib.Code.fib, hp, RubyM.bind_run, var_run, Env.lookup, List.zip, List.zipWith, List.lookup,
      beq_self_eq_true, bindO_ok, lit_run (hfs 2 (by omega) (by omega)), lit_run (hfs 1 (by omega) (by omega)),
      binop_int, binop_r_int, strDeref_int, strDeref_str, strDeref_nil, strDeref_bool, strDeref_float, strDeref_sym, evalBinOp_lt, liftE_ok, truthy_bool, show ¬ ((93 + 0 : Nat) : Int) < 2 by omega, decide_false,
      Bool.false_eq_true, ite_false,
      evalBinOp_sub (hfs (((93 + 0 : Nat) : Int) - 1) (by omega) (by omega)),
      evalBinOp_sub (hfs (((93 + 0 : Nat) : Int) - 2) (by omega) (by omega)), e1, e2, h92, h91]
    have i92 : inInt64 (fibSpec 92 : Int) = true := by rw [fibSpec_92]; decide
    have i91 : inInt64 (fibSpec 91 : Int) = true := by
      have : fibSpec 92 = fibSpec 90 + fibSpec 91 := rfl
      have hmin : int64Min = -9223372036854775808 := rfl
      rw [fibSpec_92] at this
      simp only [inInt64, Bool.and_eq_true, decide_eq_true_eq]
      omega
    rw [hc, evalBinOp_add_overflow i92 i91 hov]
    rfl
  · have e1 : ((93 + (d + 1) : Nat) : Int) - 1 = ((93 + d : Nat) : Int) := by omega
    obtain ⟨st', hst', hout⟩ := ih (by omega) k (by omega) { st with env := [("n", .int ((93 + (d + 1) : Nat) : Int))] }
    refine ⟨_, table_call_error (m := Fib.fib) (e := .exc "RangeError" s!"integer overflow in {"+"}") (st2 := st')
      rfl rfl ?_, by simpa using hout⟩
    rw [hbase]
    simp only [Fib.Code.fib, hp, RubyM.bind_run, var_run, Env.lookup, List.zip, List.zipWith, List.lookup,
      beq_self_eq_true, bindO_ok, lit_run (hfs 2 (by omega) (by omega)), lit_run (hfs 1 (by omega) (by omega)),
      binop_r_int, strDeref_int, strDeref_str, strDeref_nil, strDeref_bool, strDeref_float, strDeref_sym, evalBinOp_lt, liftE_ok, truthy_bool, show ¬ ((93 + (d + 1) : Nat) : Int) < 2 by omega,
      decide_false, Bool.false_eq_true, ite_false,
      evalBinOp_sub (hfs (((93 + (d + 1) : Nat) : Int) - 1) (by omega) (by omega)), e1, hst', bindO_error]

/-- **fib.rb の `fib` は、CRuby モードの意味論で、どんな n でも `fibSpec n` を出力する**（新しい土台から。`fib_rb_cruby` と同じ主張）。 -/
theorem fib_rb_cruby (n : Nat) :
    ∃ N, ∀ fuel, N ≤ fuel →
      runProgram .cruby fuel [.defn Fib.fib, .expr (.puts [.call "fib" [.int n]])] =
        DSL.expected (fibSpec n : Int) := by
  rw [← expectedLines_int]
  exact callsProgram_correct .cruby [Fib.fib] [("fib", [(n : Int)])] [.int (fibSpec n)]
    (fun _ _ _ _ => fits_cruby _)
    ⟨n + 1, fun k hk => .cons (fun st => fib_call .cruby n (.inl rfl) k hk _ rfl st) .nil⟩

/-- **fib.rb の `fib` は、Spinel モードの意味論で、n ≤ 92 なら `fibSpec n` を出力する**（新しい土台から）。 -/
theorem fib_rb_spinel (n : Nat) (h : n ≤ 92) :
    ∃ N, ∀ fuel, N ≤ fuel →
      runProgram .spinel fuel [.defn Fib.fib, .expr (.puts [.call "fib" [.int n]])] =
        DSL.expected (fibSpec n : Int) := by
  rw [← expectedLines_int]
  exact callsProgram_correct .spinel [Fib.fib] [("fib", [(n : Int)])] [.int (fibSpec n)]
    (fun fx hfx x hx => by
      simp at hfx; subst hfx; simp at hx; subst hx; exact fits_of_nonneg (by omega) (by omega))
    ⟨n + 1, fun k hk => .cons (fun st => fib_call .spinel n (.inr h) k hk _ rfl st) .nil⟩

/-- **fib.rb の `fib` は、Spinel モードの意味論で、93 ≤ n（≤ int64 の最大値）なら何も出力せずに RangeError で止まる**（新しい土台から）。 -/
theorem fib_rb_spinel_overflow (n : Nat) (h1 : 93 ≤ n) (h2 : (n : Int) ≤ int64Max) :
    ∃ N, ∀ fuel, N ≤ fuel → ∃ msg,
      runProgram .spinel fuel [.defn Fib.fib, .expr (.puts [.call "fib" [.int n]])] =
        { stdout := "", error := some (.exc "RangeError" msg) } := by
  obtain ⟨d, rfl⟩ : ∃ d, n = 93 + d := ⟨n - 93, by omega⟩
  have hmax : int64Max = 9223372036854775807 := rfl
  suffices h : ∃ N, ∀ fuel, N ≤ fuel →
      runProgram .spinel fuel [.defn Fib.fib, .expr (.puts [.call "fib" [.int ((93 + d : Nat) : Int)]])] =
        { stdout := "", error := some (.exc "RangeError" s!"integer overflow in {"+"}") } by
    obtain ⟨N, hN⟩ := h
    exact ⟨N, fun fuel hf => ⟨_, hN fuel hf⟩⟩
  refine (runDenote_correct .spinel _ _ (by simp)).2 ⟨93 + d + 1, fun k hk => ?_⟩
  obtain ⟨st', hst', hout⟩ := fib_call_overflow d h2 k hk { mode := .spinel, fuel := k } rfl { env := [], out := [] }
  have hlit : evalLit .spinel ((93 + d : Nat) : Int) = .ok (.int ((93 + d : Nat) : Int)) :=
    evalLit_of_fits (fits_of_nonneg (by omega) (by omega))
  rw [runDenote_eq, denoteTop_defn _ _ _ _ (by decide +kernel)]
  simp only [denoteTop_expr, denote_puts, denoteArgs_cons, denote_call, denoteArgs_nil, denote_int,
    hlit, liftE_ok, bindO_ok, hst', bindO_error]
  have hh : Program.hasHandler [.defn Fib.fib, .expr (.puts [.call "fib" [.int ((93 + d : Nat) : Int)]])] = false := by
    simp [Program.hasHandler, TopStmt.hasHandler, MethodDef.hasHandler, Expr.hasHandler, Expr.hasHandlerList, Fib.fib]
  rw [RunResult.adjust_of_safe (.inl hh)]
  simp [toRunResult, spinelPromotion, St.stdout, hout, Program.hasWhile, TopStmt.hasWhile,
    Fib.fib, Expr.hasWhile, Expr.hasWhileList, Program.hasBigLit, TopStmt.hasBigLit, MethodDef.hasBigLit, Expr.hasBigLit, Expr.hasBigLitList,
    inInt64, int64Min, int64Max]
  have h2' : ((93 + d : Nat) : Int) ≤ 9223372036854775807 := hmax ▸ h2
  push_cast at h2'
  exact ⟨decide_eq_true (by omega), decide_eq_true h2'⟩

/-- **fib.rb をそのまま実行すると、どちらのモードでも `6765` を1行出力して正常終了する**（新しい土台から）。 -/
theorem fib_rb_program (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel Fib.program = { stdout := "6765\n", error := none } := by
  have hmax : int64Max = 9223372036854775807 := rfl
  have h20 : fibSpec 20 = 6765 := by
    have := DSL.Examples.fibIter_eq 20 0
    simp only [Nat.zero_add] at this
    rw [← this]; decide
  have h := callsProgram_correct m [Fib.fib] [("fib", [20])] [.int (fibSpec 20)]
    (fun fx hfx x hx => by
      simp at hfx; subst hfx; simp at hx; subst hx; exact fits_of_nonneg (by omega) (by omega))
    ⟨21, fun k hk => .cons (fun st => fib_call m 20 (by cases m <;> simp) k hk _ rfl st) .nil⟩
  rw [h20] at h
  exact h

/-! ## 定理と同じ主張であることの確認

`RubyExamples.lean`の fib.rb / gcd.rb の定理は、Ruby の AST を `GenFn` に持ち上げて、凍結済みの
`GenCodegenCorrect` から出していた。上の同名の定理は、持ち上げを使わずに新しい土台
（読める Lean のコードと `runDenote_correct`）から出したもの。主張（型）がちょうど同じことを `rfl` で確かめる。 -/

example : type_of% @FromRuby.fib_rb_cruby = type_of% @fib_rb_cruby := rfl
example : type_of% @FromRuby.fib_rb_spinel = type_of% @fib_rb_spinel := rfl
example : type_of% @FromRuby.fib_rb_spinel_overflow = type_of% @fib_rb_spinel_overflow := rfl
example : type_of% @FromRuby.fib_rb_program = type_of% @fib_rb_program := rfl

/-- **トップレベルの呼び出しの仕様**: `fib(20)` は 6765 を返す（メソッドの仕様 `fib_call` から）。 -/
theorem call_specs (m : IntMode) : CallSpecs m := by
  have h20 : fibSpec 20 = 6765 := by
    have := DSL.Examples.fibIter_eq 20 0
    simp only [Nat.zero_add] at this
    rw [← this]; decide
  refine ⟨21, fun k hk st => ?_⟩
  have := fib_call m 20 (by cases m <;> simp) k (by omega) { mode := m, fuel := k } rfl st
  rw [h20] at this
  exact this

/-- **fib.rb 全体の出力**（`ProgramOutput`）を、呼び出しの仕様から示す（呼び出しの仕様から先は `bin/spinelean` が作った
`program_output_of_calls`）。上の `fib_rb_program` と同じ主張。 -/
theorem program_output : ProgramOutput := program_output_of_calls call_specs

example : ProgramOutput := fib_rb_program

end SpinelSem.Specs.Fib
