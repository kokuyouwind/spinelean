import SpinelSem.StringLemmas
import SpinelSem.RubyExamples
import SpinelSem.GenExamples
import SpinelSem.FromRuby.Fib
import SpinelSem.FromRuby.Gcd
import SpinelSem.FromRuby.EvenOdd
import SpinelSem.FromRuby.Prime
import SpinelSem.FromRuby.Collatz

set_option linter.unusedSimpArgs false

namespace SpinelSem.Balas

open SpinelSem.FromRuby
open SpinelSem.DSL.Examples (fibSpec fibSpec_mono fibSpec_92 fibSpec_93)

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
    bindO_ok, lit_run (hf 2 (by omega) (by omega)), lit_run (hf 1 (by omega) (by omega)), binop_run, evalBinOp_lt,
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
      lit_run (hf 1 (by omega) (by omega)), lit_run (hf 2 (by omega) (by omega)), binop_run,
      evalBinOp_sub (fits_of_or (by rw [hc]; rcases hn with h | h; exact .inl h; exact .inr (by omega)) :
        Fits c.mode (((j + 2 : Nat) : Int) - 1)),
      evalBinOp_sub (fits_of_or (by rw [hc]; rcases hn with h | h; exact .inl h; exact .inr (by omega)) :
        Fits c.mode (((j + 2 : Nat) : Int) - 2)),
      liftE_ok, e1, e2, ih1, ih0, evalBinOp_add hsum]
    have : fibSpec (j + 2) = fibSpec j + fibSpec (j + 1) := rfl
    rw [this]; push_cast; rw [Int.add_comm]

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
    refine ⟨{ st with env := [("n", .int ((93 + 0 : Nat) : Int))] },
      table_call_error (m := Fib.fib) rfl rfl ?_, rfl⟩
    rw [hbase]
    simp only [Fib.Code.fib, hp, RubyM.bind_run, var_run, Env.lookup, List.zip, List.zipWith, List.lookup,
      beq_self_eq_true, bindO_ok, lit_run (hfs 2 (by omega) (by omega)), lit_run (hfs 1 (by omega) (by omega)),
      binop_run, evalBinOp_lt, liftE_ok, truthy_bool, show ¬ ((93 + 0 : Nat) : Int) < 2 by omega, decide_false,
      Bool.false_eq_true, ite_false,
      evalBinOp_sub (hfs (((93 + 0 : Nat) : Int) - 1) (by omega) (by omega)),
      evalBinOp_sub (hfs (((93 + 0 : Nat) : Int) - 2) (by omega) (by omega)), e1, e2, h92, h91]
    show liftE _ (c.mode.check "+" _) = _
    rw [hc, check_spinel_overflow hov]
    rfl
  · have e1 : ((93 + (d + 1) : Nat) : Int) - 1 = ((93 + d : Nat) : Int) := by omega
    obtain ⟨st', hst', hout⟩ := ih (by omega) k (by omega) { st with env := [("n", .int ((93 + (d + 1) : Nat) : Int))] }
    refine ⟨st', table_call_error (m := Fib.fib) rfl rfl ?_, hout⟩
    rw [hbase]
    simp only [Fib.Code.fib, hp, RubyM.bind_run, var_run, Env.lookup, List.zip, List.zipWith, List.lookup,
      beq_self_eq_true, bindO_ok, lit_run (hfs 2 (by omega) (by omega)), lit_run (hfs 1 (by omega) (by omega)),
      binop_run, evalBinOp_lt, liftE_ok, truthy_bool, show ¬ ((93 + (d + 1) : Nat) : Int) < 2 by omega,
      decide_false, Bool.false_eq_true, ite_false,
      evalBinOp_sub (hfs (((93 + (d + 1) : Nat) : Int) - 1) (by omega) (by omega)), e1, hst', bindO_error]

theorem expectedLines_int (v : Int) : expectedLines [.int v] = DSL.expected v := by
  simp [expectedLines, DSL.expected, Value.toS]

/-- **fib.rb の `fib` は、CRuby モードの意味論で、どんな n でも `fibSpec n` を出力する**（新しい土台から。段階0の `fib_rb_cruby` と同じ主張）。 -/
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
  rw [runDenote_eq]
  simp only [denoteTop_defn, denoteTop_expr, denote_puts, denoteArgs_cons, denote_call, denoteArgs_nil, denote_int,
    hlit, liftE_ok, bindO_ok, List.reverse_nil, List.nil_append, hst', bindO_error]
  simp [toRunResult, RunResult.adjust, spinelPromotion, St.stdout, hout, Program.hasWhile, TopStmt.hasWhile,
    Fib.fib, Expr.hasWhile, Expr.hasWhileList]

/-! ## gcd.rb -/

/-- gcd(a, b) の呼び出しは `Nat.gcd a b` を返し、状態を変えない（a, b はモードの範囲に収まる非負の整数）。 -/
theorem gcd_call (m : IntMode) (b : Nat) : ∀ (a : Nat),
    (m = .cruby ∨ ((a : Int) ≤ int64Max ∧ (b : Int) ≤ int64Max)) → ∀ k, b + 1 ≤ k →
    ∀ (c : Ctx), c.mode = m → ∀ st,
      table [Gcd.gcd] k "gcd" [.int a, .int b] c st = (.ok (.int (Nat.gcd a b)), st) := by
  induction b using Nat.strongRecOn with
  | ind b ih =>
  intro a hab k hk c hc st
  have hmax : int64Max = 9223372036854775807 := rfl
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hfs : ∀ z : Int, 0 ≤ z → z ≤ 9223372036854775807 → Fits c.mode z := fun z h0 h1 => fits_of_nonneg h0 h1
  have hp : Gcd.gcd.params = ["a", "b"] := rfl
  refine table_call_pure { st with env := [("a", .int a), ("b", .int b)] } (m := Gcd.gcd) rfl rfl ?_ rfl
  rw [Gcd.Code.gcd_eq]
  have hab' : ("b" == "a") = false := by decide
  simp only [Gcd.Code.gcd, hp, RubyM.bind_run, var_run, Env.lookup, List.zip, List.zipWith, List.lookup,
    beq_self_eq_true, hab', bindO_ok, lit_run (hfs 0 (by omega) (by omega)), binop_run, evalBinOp_eq, liftE_ok,
    truthy_bool]
  cases b with
  | zero => simp [var_run, Env.lookup, List.lookup]
  | succ b =>
    have hmod : Int.fmod ((a : Nat) : Int) ((b + 1 : Nat) : Int) = ((a % (b + 1) : Nat) : Int) :=
      (Int.ofNat_fmod a (b + 1)).symm
    have hlt : a % (b + 1) < b + 1 := Nat.mod_lt _ (by omega)
    have hfit : Fits c.mode ((a % (b + 1) : Nat) : Int) := by
      rw [hc]; exact fits_of_or (by rcases hab with h | ⟨h1, h2⟩; exact .inl h; exact .inr ⟨by omega, by omega⟩)
    have ih' := ih (a % (b + 1)) hlt (b + 1)
      (by rcases hab with h | ⟨h1, h2⟩; exact .inl h; exact .inr ⟨by omega, by omega⟩) k (by omega) c hc
    have hg : Nat.gcd a (b + 1) = Nat.gcd (b + 1) (a % (b + 1)) := by
      rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
    simp only [show ¬ (((b + 1 : Nat) : Int) = 0) by omega, decide_false, Bool.false_eq_true, ite_false,
      RubyM.bind_run, var_run, Env.lookup, List.lookup, beq_self_eq_true, hab', bindO_ok, binop_run,
      evalBinOp_mod (show ((b + 1 : Nat) : Int) ≠ 0 by omega) (hmod ▸ hfit), hmod, liftE_ok, ih', hg]

/-- **gcd.rb の `gcd` は、CRuby モードの意味論で、非負の a, b に対して `Nat.gcd a b` を出力する**（新しい土台から）。 -/
theorem gcd_rb_cruby (a b : Nat) :
    ∃ N, ∀ fuel, N ≤ fuel →
      runProgram .cruby fuel [.defn Gcd.gcd, .expr (.puts [.call "gcd" [.int a, .int b]])] =
        DSL.expected (Nat.gcd a b : Int) := by
  rw [← expectedLines_int]
  exact callsProgram_correct .cruby [Gcd.gcd] [("gcd", [(a : Int), (b : Int)])] [.int (Nat.gcd a b)]
    (fun _ _ _ _ => fits_cruby _)
    ⟨b + 1, fun k hk => .cons (fun st => gcd_call .cruby b a (.inl rfl) k hk _ rfl st) .nil⟩

/-- **gcd.rb の `gcd` は、Spinel モードの意味論で、int64 に収まる非負の a, b に対して `Nat.gcd a b` を出力する**（新しい土台から）。 -/
theorem gcd_rb_spinel (a b : Nat) (ha : (a : Int) ≤ int64Max) (hb : (b : Int) ≤ int64Max) :
    ∃ N, ∀ fuel, N ≤ fuel →
      runProgram .spinel fuel [.defn Gcd.gcd, .expr (.puts [.call "gcd" [.int a, .int b]])] =
        DSL.expected (Nat.gcd a b : Int) := by
  have hmax : int64Max = 9223372036854775807 := rfl
  rw [← expectedLines_int]
  exact callsProgram_correct .spinel [Gcd.gcd] [("gcd", [(a : Int), (b : Int)])] [.int (Nat.gcd a b)]
    (fun fx hfx x hx => by
      simp at hfx; subst hfx; simp at hx
      rcases hx with rfl | rfl <;> exact fits_of_nonneg (by omega) (by omega))
    ⟨b + 1, fun k hk => .cons (fun st => gcd_call .spinel b a (.inr ⟨ha, hb⟩) k hk _ rfl st) .nil⟩

/-- **gcd.rb をそのまま実行すると、どちらのモードでも `6` と `21` を1行ずつ出力して正常終了する**（新しい土台から）。 -/
theorem gcd_rb_program (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel →
      runProgram m fuel Gcd.program = { stdout := "6\n21\n", error := none } := by
  have hmax : int64Max = 9223372036854775807 := rfl
  have h := callsProgram_correct m [Gcd.gcd] [("gcd", [48, 18]), ("gcd", [1071, 462])]
    [.int (Nat.gcd 48 18), .int (Nat.gcd 1071 462)]
    (fun fx hfx x hx => by
      simp at hfx
      rcases hfx with rfl | rfl <;> simp at hx <;> rcases hx with rfl | rfl <;>
        exact fits_of_nonneg (by omega) (by omega))
    ⟨463, fun k hk => .cons (fun st => gcd_call m 18 48 (by cases m <;> simp [hmax]) k (by omega) _ rfl st)
      (.cons (fun st => gcd_call m 462 1071 (by cases m <;> simp [hmax]) k (by omega) _ rfl st) .nil)⟩
  exact h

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

/-! ## even_odd.rb（相互再帰） -/

/-- `even?(n)` は n が偶数かを、`odd?(n)` は n が奇数かを返し、状態を変えない（n はモードの範囲に収まる非負の整数）。 -/
theorem evenOdd_call (m : IntMode) (n : Nat) (hn : m = .cruby ∨ (n : Int) ≤ int64Max) (k : Nat)
    (hk : n + 1 ≤ k) (c : Ctx) (hc : c.mode = m) (st : St) :
    table [EvenOdd.«odd?», EvenOdd.«even?»] k "even?" [.int n] c st = (.ok (.bool (decide (n % 2 = 0))), st) ∧
    table [EvenOdd.«odd?», EvenOdd.«even?»] k "odd?" [.int n] c st = (.ok (.bool (decide (n % 2 = 1))), st) := by
  have hmax : int64Max = 9223372036854775807 := rfl
  induction n generalizing k st with
  | zero => ?_
  | succ n ih => ?_
  all_goals
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hfs : ∀ z : Int, 0 ≤ z → z ≤ 9223372036854775807 → Fits c.mode z := fun z h0 h1 => fits_of_nonneg h0 h1
    have hpe : EvenOdd.«even?».params = ["n"] := rfl
    have hpo : EvenOdd.«odd?».params = ["n"] := rfl
  · constructor
    · refine table_call_pure { st with env := [("n", .int ((0 : Nat) : Int))] } (m := EvenOdd.«even?») rfl rfl ?_ rfl
      rw [EvenOdd.Code.«even?_eq»]
      simp [rubym, EvenOdd.Code.«even?», hpe]
    · refine table_call_pure { st with env := [("n", .int ((0 : Nat) : Int))] } (m := EvenOdd.«odd?») rfl rfl ?_ rfl
      rw [EvenOdd.Code.«odd?_eq»]
      simp [rubym, EvenOdd.Code.«odd?», hpo]
  · have hsub : Fits c.mode (((n + 1 : Nat) : Int) - 1) := by
      rw [hc]; exact fits_of_or (by rcases hn with h | h; exact .inl h; exact .inr ⟨by omega, by omega⟩)
    have e1 : ((n + 1 : Nat) : Int) - 1 = ((n : Nat) : Int) := by omega
    have ih' := ih (by rcases hn with h | h; exact .inl h; exact .inr (by omega)) k (by omega)
    have ihe := fun st => (ih' st).1
    have iho := fun st => (ih' st).2
    have hne : ¬ (((n + 1 : Nat) : Int) = 0) := by omega
    constructor
    · refine table_call_pure { st with env := [("n", .int ((n + 1 : Nat) : Int))] } (m := EvenOdd.«even?»)
        rfl rfl ?_ rfl
      rw [EvenOdd.Code.«even?_eq»]
      simp only [EvenOdd.Code.«even?», hpe, RubyM.bind_run, var_run, Env.lookup, List.zip, List.zipWith,
        List.lookup, beq_self_eq_true, bindO_ok, lit_run (hfs 0 (by omega) (by omega)),
        lit_run (hfs 1 (by omega) (by omega)), binop_run, evalBinOp_eq, evalBinOp_sub hsub, liftE_ok, truthy_bool,
        hne, decide_false, Bool.false_eq_true, ite_false, e1, iho]
      congr 3; apply decide_eq_decide.mpr; omega
    · refine table_call_pure { st with env := [("n", .int ((n + 1 : Nat) : Int))] } (m := EvenOdd.«odd?»)
        rfl rfl ?_ rfl
      rw [EvenOdd.Code.«odd?_eq»]
      simp only [EvenOdd.Code.«odd?», hpo, RubyM.bind_run, var_run, Env.lookup, List.zip, List.zipWith,
        List.lookup, beq_self_eq_true, bindO_ok, lit_run (hfs 0 (by omega) (by omega)),
        lit_run (hfs 1 (by omega) (by omega)), binop_run, evalBinOp_eq, evalBinOp_sub hsub, liftE_ok, truthy_bool,
        hne, decide_false, Bool.false_eq_true, ite_false, e1, ihe]
      congr 3; apply decide_eq_decide.mpr; omega

/-- **even_odd.rb の `even?` は、どちらのモードでも、int64 に収まる非負の n に対して「n が偶数か」を出力する。** -/
theorem even_rb (m : IntMode) (n : Nat) (hn : (n : Int) ≤ int64Max) :
    ∃ N, ∀ fuel, N ≤ fuel →
      runProgram m fuel [.defn EvenOdd.«even?», .defn EvenOdd.«odd?», .expr (.puts [.call "even?" [.int n]])] =
        { stdout := if n % 2 = 0 then "true\n" else "false\n", error := none } := by
  have hmax : int64Max = 9223372036854775807 := rfl
  have h := callsProgram_correct m [EvenOdd.«even?», EvenOdd.«odd?»] [("even?", [(n : Int)])]
    [.bool (decide (n % 2 = 0))]
    (fun fx hfx x hx => by
      simp at hfx; subst hfx; simp at hx; subst hx; exact fits_of_nonneg (by omega) (by omega))
    ⟨n + 1, fun k hk => .cons (fun st => (evenOdd_call m n (.inr hn) k hk _ rfl st).1) .nil⟩
  refine h.imp fun N hN fuel hf => (hN fuel hf).trans ?_
  by_cases h2 : n % 2 = 0 <;> simp [expectedLines, Value.toS, h2]

/-- **even_odd.rb をそのまま実行すると、どちらのモードでも `true`、`false`、`true` を出力して正常終了する。** -/
theorem evenOdd_rb_program (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel →
      runProgram m fuel EvenOdd.program = { stdout := "true\nfalse\ntrue\n", error := none } := by
  have hmax : int64Max = 9223372036854775807 := rfl
  have h := callsProgram_correct m [EvenOdd.«even?», EvenOdd.«odd?»]
    [("even?", [10]), ("odd?", [10]), ("odd?", [7])]
    [.bool (decide (10 % 2 = 0)), .bool (decide (10 % 2 = 1)), .bool (decide (7 % 2 = 1))]
    (fun fx hfx x hx => by
      simp at hfx
      rcases hfx with rfl | rfl | rfl <;> simp at hx <;> subst hx <;> exact fits_of_nonneg (by omega) (by omega))
    ⟨11, fun k hk => .cons (fun st => (evenOdd_call m 10 (.inr (by omega)) k hk _ rfl st).1)
      (.cons (fun st => (evenOdd_call m 10 (.inr (by omega)) k hk _ rfl st).2)
        (.cons (fun st => (evenOdd_call m 7 (.inr (by omega)) k (by omega) _ rfl st).2) .nil))⟩
  exact h

/-! ## prime.rb（while とローカル変数の再代入） -/

/-- 素数（Mathlib を使わないので自前で定義する）。 -/
def IsPrime (n : Nat) : Prop := 2 ≤ n ∧ ∀ d, d ∣ n → d = 1 ∨ d = n

instance : DecidablePred IsPrime := fun n =>
  decidable_of_iff (2 ≤ n ∧ ∀ d, d < n + 1 → d ∣ n → d = 1 ∨ d = n)
    ⟨fun ⟨h1, h2⟩ => ⟨h1, fun d hd => h2 d (by have := Nat.le_of_dvd (by omega) hd; omega) hd⟩,
     fun ⟨h1, h2⟩ => ⟨h1, fun d _ hd => h2 d hd⟩⟩

/-- `[2, i)` に約数がなく、`(i - 1)² ≤ n < i²` なら、n は素数（逆も）。 -/
theorem prime_iff (n i : Nat) (hn : 2 ≤ n) (hi : 2 ≤ i) (hsq : (i - 1) * (i - 1) ≤ n) (hlt : n < i * i) :
    (∀ d, 2 ≤ d → d < i → ¬ d ∣ n) ↔ IsPrime n := by
  constructor
  · intro h
    refine ⟨hn, fun d hd => ?_⟩
    obtain ⟨e, he⟩ := hd
    by_cases hd1 : d = 1
    · exact .inl hd1
    · right
      have hd0 : d ≠ 0 := by rintro rfl; simp at he; omega
      have he0 : e ≠ 0 := by rintro rfl; simp at he; omega
      have hdi : i ≤ d := Nat.le_of_not_lt fun hlt => h d (by omega) hlt ⟨e, he⟩
      by_cases he1 : e = 1
      · subst he1; simp at he; exact he.symm
      · exfalso
        have hei : e < i := Nat.lt_of_not_le fun hie => by
          have := Nat.mul_le_mul hdi hie
          omega
        exact h e (by omega) hei ⟨d, by rw [he, Nat.mul_comm]⟩
  · intro hp d hd2 hdi hdv
    rcases hp.2 d hdv with h | h
    · omega
    · subst h
      have : 2 * (i - 1) ≤ (i - 1) * (i - 1) := Nat.mul_le_mul (by omega) (Nat.le_refl _)
      omega

theorem prime_body (n : Nat) (c : Ctx) (hm : c.mode = .cruby ∨ n ≤ 2 ^ 62) (hfuel : n + 1 < c.fuel)
    (call : Callee) (st : St) :
    ∃ b st', Prime.Code.«prime?» call c { st with env := [("n", .int n)] } = (.ok (.bool b), st') ∧
      (st'.out, st'.heap) = (st.out, st.heap) ∧ (b = true ↔ IsPrime n) := by
  have hfs : ∀ z : Int, 0 ≤ z → z ≤ 9223372036854775807 → Fits c.mode z := fun z h0 h1 => fits_of_nonneg h0 h1
  simp only [Prime.Code.«prime?», RubyM.bind_run, var_run, Env.lookup, List.lookup, beq_self_eq_true, bindO_ok,
    lit_run (hfs 2 (by omega) (by omega)), binop_run, evalBinOp_lt, liftE_ok, truthy_bool]
  by_cases h2 : n < 2
  · have : ¬ IsPrime n := fun h => by have := h.1; omega
    simp [show (n : Int) < 2 by omega, this]
  · simp only [show ¬ ((n : Int) < 2) by omega, decide_false, Bool.false_eq_true, ite_false, RubyM.bind_run,
      bindO_ok, lit_run (hfs 2 (by omega) (by omega)), assign_run, RubyM.pure_run]
    generalize hW : whileM _ _ c _ = W
    have hmax : (9223372036854775807 : Int) = 9223372036854775807 := rfl
    let P : St → Prop := fun s => (s.out, s.heap) = (st.out, st.heap) ∧ ∃ i : Nat, 2 ≤ i ∧ (i - 1) * (i - 1) ≤ n ∧
      s.env.lookup "n" = .int n ∧ s.env.lookup "i" = .int i ∧
      ∃ b : Bool, s.env.lookup "r" = .bool b ∧ (b = true ↔ ∀ d, 2 ≤ d → d < i → ¬ d ∣ n)
    let Q : St → Prop := fun s => (s.out, s.heap) = (st.out, st.heap) ∧ ∃ i : Nat, 2 ≤ i ∧ (i - 1) * (i - 1) ≤ n ∧ n < i * i ∧
      ∃ b : Bool, s.env.lookup "r" = .bool b ∧ (b = true ↔ ∀ d, 2 ≤ d → d < i → ¬ d ∣ n)
    let μ : St → Nat := fun s => match s.env.lookup "i" with
      | .int i => ((n : Int) + 1 - i).toNat
      | _ => 0
    have hres := whileM_inv_eq hW P Q μ ?step ?p0 ?μ0
    case p0 =>
      refine ⟨rfl, 2, by omega, by omega, rfl, ?_, true, ?_, ?_⟩
      · simp [Env.lookup_set_of_ne, Env.lookup_set_self]
      · simp [Env.lookup_set_self]
      · simp; intro d h1 h2; omega
    case μ0 =>
      simp only [μ, Env.lookup_set_of_ne _ _ (show "i" ≠ "r" by decide), Env.lookup_set_self]
      omega
    case step =>
      clear hW
      rintro s ⟨hout, i, hi2, hsq, hn, hi, b, hr, hb⟩
      -- i * i が範囲に収まる
      have hii : Fits c.mode ((i : Int) * (i : Int)) := by
        rcases hm with h | h
        · rw [h]; exact fits_cruby _
        · have h31 : i - 1 ≤ 2 ^ 31 := by
            refine Nat.le_of_not_lt fun hgt => ?_
            have := Nat.mul_le_mul hgt hgt
            have : (2 ^ 31 + 1) * (2 ^ 31 + 1) ≤ n := Nat.le_trans this hsq
            omega
          have h31' : (i : Int) ≤ 2147483649 := by omega
          have : (i : Int) * i ≤ 2147483649 * 2147483649 :=
            Int.mul_le_mul h31' h31' (by omega) (by omega)
          exact fits_of_nonneg (Int.mul_nonneg (by omega) (by omega)) (Int.le_trans this (by decide))
      refine ⟨.bool (decide ((i : Int) * i ≤ n)), s, ?_, ?_, ?_⟩
      · simp only [RubyM.bind_run, var_run, hi, hn, bindO_ok, binop_run, evalBinOp_mul hii, evalBinOp_le, liftE_ok]
      · intro hc
        simp only [truthy_bool, decide_eq_true_eq] at hc
        have hcn : i * i ≤ n := by exact_mod_cast hc
        have hin : i ≤ n := Nat.le_trans (Nat.le_mul_self i) hcn
        have hi0 : (i : Int) ≠ 0 := by omega
        have hmod : Int.fmod (n : Int) (i : Int) = ((n % i : Nat) : Int) := (Int.ofNat_fmod n i).symm
        have hfit : ∀ z : Int, 0 ≤ z → z ≤ n + 1 → Fits c.mode z := fun z h0 h1 =>
          fits_of_or (by rcases hm with h | h; exact .inl h; exact .inr ⟨h0, by omega⟩)
        have hfm : Fits c.mode (Int.fmod (n : Int) (i : Int)) := by
          rw [hmod]; exact hfit _ (by omega) (by have := Nat.mod_le n i; omega)
        have hadd : Fits c.mode ((i : Int) + 1) := hfit _ (by omega) (by omega)
        by_cases hd : n % i = 0
        · refine ⟨.int ((i : Int) + 1),
            { s with env := (s.env.set "r" (.bool false)).set "i" (.int ((i : Int) + 1)) }, ?_, ?_, ?_⟩
          · simp [RubyM.bind_run, var_run, hi, hn, binop_run, evalBinOp_mod hi0 hfm, hmod, liftE_ok,
              lit_run (hfit 0 (by omega) (by omega)), lit_run (hfit 1 (by omega) (by omega)), evalBinOp_eq, hd,
              assign_run, Env.lookup_set_of_ne, evalBinOp_add hadd]
          · refine ⟨hout, i + 1, by omega, by simpa using hcn, ?_, ?_, false, ?_, ?_⟩
            · simp [Env.lookup_set_of_ne, hn]
            · simp [Env.lookup_set_self]
            · simp [Env.lookup_set_of_ne, Env.lookup_set_self]
            · simp only [Bool.false_eq_true, false_iff]
              intro h
              exact h i hi2 (by omega) (Nat.dvd_of_mod_eq_zero hd)
          · simp only [μ, hi, Env.lookup_set_self]
            omega
        · refine ⟨.int ((i : Int) + 1), { s with env := s.env.set "i" (.int ((i : Int) + 1)) }, ?_, ?_, ?_⟩
          · have hd' : ¬ (((n % i : Nat) : Int) = 0) := by omega
            have hd'' : ¬ ((n : Int) % (i : Int) = 0) := by omega
            simp [hd'', RubyM.bind_run, var_run, hi, hn, binop_run, evalBinOp_mod hi0 hfm, hmod, liftE_ok,
              lit_run (hfit 0 (by omega) (by omega)), lit_run (hfit 1 (by omega) (by omega)), evalBinOp_eq, hd',
              assign_run, evalBinOp_add hadd]
          · refine ⟨hout, i + 1, by omega, by simpa using hcn, ?_, ?_, b, ?_, ?_⟩
            · simp [Env.lookup_set_of_ne, hn]
            · simp [Env.lookup_set_self]
            · simp [Env.lookup_set_of_ne, hr]
            · rw [hb]
              constructor
              · intro h d h1 h2 hdv
                by_cases hdi : d = i
                · subst hdi; exact hd (Nat.mod_eq_zero_of_dvd hdv)
                · exact h d h1 (by omega) hdv
              · intro h d h1 h2; exact h d h1 (by omega)
          · simp only [μ, hi, Env.lookup_set_self]
            omega
      · intro hc
        simp only [truthy_bool, decide_eq_false_iff_not, Int.not_le] at hc
        exact ⟨hout, i, hi2, hsq, by exact_mod_cast hc, b, hr, hb⟩
    obtain ⟨s', rfl, hout, i, hi2, hsq, hlt, b, hr, hb⟩ := hres
    simp only [bindO_ok, var_run, hr]
    exact ⟨b, s', rfl, hout, hb.trans (prime_iff n i (by omega) hi2 hsq hlt)⟩

/-- `prime?(n)` の呼び出しは「n が素数か」を返し、状態を変えない。while の上限は n + 2 以上、
Spinel モードでは n ≤ 2^62（`i * i` が int64 に収まるため）。 -/
theorem prime_call (n : Nat) (k : Nat) (c : Ctx) (hm : c.mode = .cruby ∨ n ≤ 2 ^ 62) (hfuel : n + 1 < c.fuel)
    (st : St) :
    table [Prime.«prime?»] (k + 1) "prime?" [.int n] c st = (.ok (.bool (decide (IsPrime n))), st) := by
  obtain ⟨b, st', h, hout, hb⟩ := prime_body n c hm hfuel (table [Prime.«prime?»] k) st
  have hbd : b = decide (IsPrime n) := by
    cases b <;> simp_all
  subst hbd
  refine table_call_pure st' (m := Prime.«prime?») rfl rfl ?_ (congrArg Prod.fst hout) (congrArg Prod.snd hout)
  rw [Prime.Code.«prime?_eq»]
  exact h

/-- **prime.rb の `prime?` は、CRuby モードでは どんな n でも、Spinel モードでは n ≤ 2^62 なら、
「n が素数か」（`true` / `false`）を出力する。** -/
theorem prime_rb (m : IntMode) (n : Nat) (hm : m = .cruby ∨ n ≤ 2 ^ 62) :
    ∃ N, ∀ fuel, N ≤ fuel →
      runProgram m fuel [.defn Prime.«prime?», .expr (.puts [.call "prime?" [.int n]])] =
        { stdout := if IsPrime n then "true\n" else "false\n", error := none } := by
  have h := callsProgram_correct m [Prime.«prime?»] [("prime?", [(n : Int)])] [.bool (decide (IsPrime n))]
    (fun fx hfx x hx => by
      simp at hfx; subst hfx; simp at hx; subst hx
      exact fits_of_or (by rcases hm with h | h; exact .inl h; exact .inr ⟨by omega, by omega⟩))
    ⟨n + 2, fun k hk => .cons (fun st => by
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      exact prime_call n k' { mode := m, fuel := k' + 1 } hm (by simp; omega) st) .nil⟩
  refine h.imp fun N hN fuel hf => (hN fuel hf).trans ?_
  by_cases hp : IsPrime n <;> simp [expectedLines, Value.toS, hp]

/-- **prime.rb をそのまま実行すると、どちらのモードでも `true`、`false`、`true` を出力して正常終了する**（2 と 97 は素数、91 = 7 × 13）。 -/
theorem prime_rb_program (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel →
      runProgram m fuel Prime.program = { stdout := "true\nfalse\ntrue\n", error := none } := by
  have hmax : int64Max = 9223372036854775807 := rfl
  have hm : ∀ n : Nat, n ≤ 97 → m = .cruby ∨ n ≤ 2 ^ 62 := fun n h => .inr (by omega)
  have h := callsProgram_correct m [Prime.«prime?»] [("prime?", [2]), ("prime?", [91]), ("prime?", [97])]
    [.bool (decide (IsPrime 2)), .bool (decide (IsPrime 91)), .bool (decide (IsPrime 97))]
    (fun fx hfx x hx => by
      simp at hfx
      rcases hfx with rfl | rfl | rfl <;> simp at hx <;> subst hx <;> exact fits_of_nonneg (by omega) (by omega))
    ⟨99, fun k hk => by
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      exact .cons (fun st => prime_call 2 k' { mode := m, fuel := k' + 1 } (hm 2 (by omega)) (by simp; omega) st)
        (.cons (fun st => prime_call 91 k' { mode := m, fuel := k' + 1 } (hm 91 (by omega)) (by simp; omega) st)
          (.cons (fun st => prime_call 97 k' { mode := m, fuel := k' + 1 } (hm 97 (by omega)) (by simp; omega) st) .nil))⟩
  have h2 : IsPrime 2 := by decide
  have h91 : ¬ IsPrime 91 := by decide
  have h97 : IsPrime 97 := by decide
  simp only [h2, h91, h97, decide_true, decide_false] at h
  exact h

/-! ## collatz.rb（引数への再代入を含む while） -/

/-- コラッツの1手。 -/
def collatzNext (n : Nat) : Nat := if n % 2 = 0 then n / 2 else 3 * n + 1

/-- n から 1 に着くまでにちょうど k 手かかり、途中の（1 でない）値はすべて B 以下。
停止するかどうか分からない（コラッツ予想）ので、手数を関係として持つ。 -/
inductive CollatzSteps (B : Nat) : Nat → Nat → Prop
  | done : CollatzSteps B 1 0
  | step {n k : Nat} : n ≠ 1 → n ≤ B → CollatzSteps B (collatzNext n) k → CollatzSteps B n (k + 1)

/-- 具体的な値で `CollatzSteps` を確かめる（`decide` で使う）。 -/
def collatzCheck (B : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | f + 1, n, k =>
    if n = 1 then k == 0
    else decide (n ≤ B) && match k with
      | 0 => false
      | k + 1 => collatzCheck B f (collatzNext n) k

theorem collatzCheck_sound (B : Nat) : ∀ f n k, collatzCheck B f n k = true → CollatzSteps B n k
  | 0, _, _, h => by simp [collatzCheck] at h
  | f + 1, n, k, h => by
    unfold collatzCheck at h
    by_cases h1 : n = 1
    · subst h1; simp at h; subst h; exact .done
    · simp only [h1, ite_false, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨hB, h⟩ := h
      cases k with
      | zero => simp at h
      | succ k => exact .step h1 hB (collatzCheck_sound B f _ k h)

theorem collatzSteps_one {B k : Nat} (h : CollatzSteps B 1 k) : k = 0 := by
  cases h with
  | done => rfl
  | step h1 _ _ => exact absurd rfl h1

/-- `collatz_steps(n)` の本体は、n から 1 までの手数 `K` を返す。Spinel モードでは途中の値が `3B + 1 ≤ int64Max` に収まる必要がある。 -/
theorem collatz_body (n K B : Nat) (hs : CollatzSteps B n K) (c : Ctx)
    (hm : c.mode = .cruby ∨ (3 * B + 1 ≤ 9223372036854775807 ∧ K ≤ 9223372036854775807))
    (hfuel : K < c.fuel) (call : Callee) (st : St) :
    ∃ st', Collatz.Code.«collatz_steps» call c { st with env := [("n", .int n)] } = (.ok (.int K), st') ∧
      (st'.out, st'.heap) = (st.out, st.heap) := by
  have hfit : ∀ z : Int, 0 ≤ z → z ≤ 3 → Fits c.mode z := fun z h0 h1 => fits_of_nonneg h0 (by omega)
  simp only [Collatz.Code.«collatz_steps», RubyM.bind_run, bindO_ok, lit_run (hfit 0 (by omega) (by omega)),
    assign_run]
  generalize hW : whileM _ _ c _ = W
  let P : St → Prop := fun s => (s.out, s.heap) = (st.out, st.heap) ∧ ∃ x j : Nat, j ≤ K ∧ s.env.lookup "n" = .int x ∧
      s.env.lookup "steps" = .int j ∧ CollatzSteps B x (K - j)
  let Q : St → Prop := fun s => (s.out, s.heap) = (st.out, st.heap) ∧ s.env.lookup "steps" = .int K
  let μ : St → Nat := fun s => match s.env.lookup "steps" with
    | .int j => ((K : Int) - j).toNat
    | _ => 0
  have hres := whileM_inv_eq hW P Q μ ?step ?p0 ?μ0
  case p0 => exact ⟨rfl, n, 0, by omega, rfl, by simp [Env.lookup_set_self], by simpa using hs⟩
  case μ0 => simp only [μ, Env.lookup_set_self]; omega
  case step =>
    clear hW
    rintro s ⟨hout, x, j, hjK, hx, hj, hsx⟩
    refine ⟨.bool (decide ((x : Int) ≠ 1)), s, ?_, ?_, ?_⟩
    · simp [RubyM.bind_run, var_run, hx, lit_run (hfit 1 (by omega) (by omega)), binop_run, evalBinOp_ne,
        liftE_ok]
    · intro hc
      simp only [truthy_bool, decide_eq_true_eq] at hc
      have hx1 : x ≠ 1 := by omega
      obtain ⟨k', hk', hxB, hnext⟩ : ∃ k', K - j = k' + 1 ∧ x ≤ B ∧ CollatzSteps B (collatzNext x) k' := by
        generalize K - j = r at hsx
        cases hsx with
        | done => exact absurd rfl hx1
        | step _ hB hn => exact ⟨_, rfl, hB, hn⟩
      have hxfit : ∀ z : Int, 0 ≤ z → z ≤ 3 * x + 1 → Fits c.mode z := fun z h0 h1 =>
        fits_of_or (by rcases hm with h | ⟨h, _⟩; exact .inl h; exact .inr ⟨h0, by
          have : 3 * x + 1 ≤ 3 * B + 1 := by omega
          omega⟩)
      have hjfit : Fits c.mode ((j : Int) + 1) :=
        fits_of_or (by rcases hm with h | ⟨_, h⟩; exact .inl h; exact .inr ⟨by omega, by omega⟩)
      have hmod : Int.fmod (x : Int) 2 = ((x % 2 : Nat) : Int) := (Int.ofNat_fmod x 2).symm
      have hdiv : Int.fdiv (x : Int) 2 = ((x / 2 : Nat) : Int) := (Int.ofNat_fdiv x 2).symm
      have h2 : (2 : Int) ≠ 0 := by decide
      have hl0 := lit_run (c := c) (st := s) (hfit 0 (by omega) (by omega))
      by_cases hev : x % 2 = 0
      · refine ⟨.int ((j : Int) + 1),
          { s with env := (s.env.set "n" (.int ((x / 2 : Nat) : Int))).set "steps" (.int ((j : Int) + 1)) },
          ?_, ?_, ?_⟩
        · have hfm : Fits c.mode (Int.fmod (x : Int) 2) := hmod ▸ hxfit _ (by omega) (by omega)
          have hfd : Fits c.mode (Int.fdiv (x : Int) 2) := hdiv ▸ hxfit _ (by omega) (by omega)
          have hev' : (x : Int) % 2 = 0 := by omega
          simp [RubyM.bind_run, var_run, hx, binop_run, evalBinOp_mod h2 hfm, hmod, liftE_ok,
            lit_run (hfit 0 (by omega) (by omega)), lit_run (hfit 2 (by omega) (by omega)),
            lit_run (hfit 1 (by omega) (by omega)), evalBinOp_eq, hev, hev', assign_run,
            evalBinOp_div h2 hfd, hdiv, Env.lookup_set_of_ne, hj, evalBinOp_add hjfit]
        · refine ⟨hout, x / 2, j + 1, by omega, by simp [Env.lookup_set_of_ne, Env.lookup_set_self], ?_, ?_⟩
          · simp [Env.lookup_set_self]
          · have : K - (j + 1) = k' := by omega
            rw [this]
            simpa [collatzNext, hev] using hnext
        · simp only [μ, hj, Env.lookup_set_self]; omega
      · refine ⟨.int ((j : Int) + 1),
          { s with env := (s.env.set "n" (.int (3 * (x : Int) + 1))).set "steps" (.int ((j : Int) + 1)) },
          ?_, ?_, ?_⟩
        · have hfm : Fits c.mode (Int.fmod (x : Int) 2) := hmod ▸ hxfit _ (by omega) (by omega)
          have hev' : ¬ ((x : Int) % 2 = 0) := by omega
          have hodd : ¬ (((x % 2 : Nat) : Int) = 0) := by omega
          simp [RubyM.bind_run, var_run, hx, binop_run, evalBinOp_mod h2 hfm, hmod, liftE_ok,
            lit_run (hfit 0 (by omega) (by omega)), lit_run (hfit 2 (by omega) (by omega)),
            lit_run (hfit 1 (by omega) (by omega)), lit_run (hfit 3 (by omega) (by omega)), evalBinOp_eq,
            hev', hodd, assign_run, evalBinOp_mul (hxfit (3 * (x : Int)) (by omega) (by omega)),
            evalBinOp_add (hxfit (3 * (x : Int) + 1) (by omega) (by omega)), Env.lookup_set_of_ne, hj,
            evalBinOp_add hjfit]
        · refine ⟨hout, 3 * x + 1, j + 1, by omega, by simp [Env.lookup_set_of_ne, Env.lookup_set_self], ?_, ?_⟩
          · simp [Env.lookup_set_self]
          · have : K - (j + 1) = k' := by omega
            rw [this]
            simpa [collatzNext, hev] using hnext
        · simp only [μ, hj, Env.lookup_set_self]; omega
    · intro hc
      simp only [truthy_bool, decide_eq_false_iff_not, Decidable.not_not] at hc
      have hx1 : x = 1 := by omega
      subst hx1
      have := collatzSteps_one hsx
      exact ⟨hout, by rw [hj]; congr; omega⟩
  obtain ⟨s', rfl, hout, hK⟩ := hres
  exact ⟨s', by simp [var_run, hK], hout⟩

/-- `collatz_steps(n)` の呼び出しは、n から 1 までの手数 `K` を返し、状態を変えない。 -/
theorem collatz_call (n K B : Nat) (hs : CollatzSteps B n K) (k : Nat) (c : Ctx)
    (hm : c.mode = .cruby ∨ (3 * B + 1 ≤ 9223372036854775807 ∧ K ≤ 9223372036854775807))
    (hfuel : K < c.fuel) (st : St) :
    table [Collatz.«collatz_steps»] (k + 1) "collatz_steps" [.int n] c st = (.ok (.int K), st) := by
  obtain ⟨st', h, hout⟩ := collatz_body n K B hs c hm hfuel (table [Collatz.«collatz_steps»] k) st
  refine table_call_pure st' (m := Collatz.«collatz_steps») rfl rfl ?_ (congrArg Prod.fst hout) (congrArg Prod.snd hout)
  rw [Collatz.Code.«collatz_steps_eq»]
  exact h

/-- **collatz.rb の `collatz_steps` は、n から 1 まで `K` 手で着くなら `K` を出力する。**
Spinel モードでは途中の値が `(int64Max - 1) / 3` 以下で、`K` が int64 に収まることを仮定する
（`3 * n + 1` が int64 に収まるため）。CRuby モードでは途中の値の上限 `B` は何でもよい。 -/
theorem collatz_rb (m : IntMode) (n K B : Nat) (hs : CollatzSteps B n K)
    (hm : m = .cruby ∨ (3 * B + 1 ≤ 9223372036854775807 ∧ K ≤ 9223372036854775807 ∧ n ≤ 9223372036854775807)) :
    ∃ N, ∀ fuel, N ≤ fuel →
      runProgram m fuel [.defn Collatz.«collatz_steps», .expr (.puts [.call "collatz_steps" [.int n]])] =
        DSL.expected (K : Int) := by
  rw [← expectedLines_int]
  exact callsProgram_correct m [Collatz.«collatz_steps»] [("collatz_steps", [(n : Int)])] [.int K]
    (fun fx hfx x hx => by
      simp at hfx; subst hfx; simp at hx; subst hx
      exact fits_of_or (by rcases hm with h | ⟨_, _, h⟩; exact .inl h; exact .inr ⟨by omega, by omega⟩))
    ⟨K + 1, fun k hk => .cons (fun st => by
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      exact collatz_call n K B hs k' { mode := m, fuel := k' + 1 }
        (by rcases hm with h | ⟨h1, h2, _⟩; exact .inl h; exact .inr ⟨h1, h2⟩) (by simp; omega) st) .nil⟩

/-- **collatz.rb をそのまま実行すると、どちらのモードでも `0`、`8`、`111` を出力して正常終了する。** -/
theorem collatz_rb_program (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel →
      runProgram m fuel Collatz.program = { stdout := "0\n8\n111\n", error := none } := by
  have h1 : CollatzSteps 10000 1 0 := collatzCheck_sound 10000 200 1 0 (by decide)
  have h6 : CollatzSteps 10000 6 8 := collatzCheck_sound 10000 200 6 8 (by decide)
  have h27 : CollatzSteps 10000 27 111 := collatzCheck_sound 10000 200 27 111 (by decide)
  have hm : m = .cruby ∨ (3 * 10000 + 1 ≤ 9223372036854775807 ∧ 111 ≤ 9223372036854775807) := .inr ⟨by omega, by omega⟩
  have h := callsProgram_correct m [Collatz.«collatz_steps»]
    [("collatz_steps", [1]), ("collatz_steps", [6]), ("collatz_steps", [27])] [.int 0, .int 8, .int 111]
    (fun fx hfx x hx => by
      simp at hfx
      rcases hfx with rfl | rfl | rfl <;> simp at hx <;> subst hx <;> exact fits_of_nonneg (by omega) (by omega))
    ⟨112, fun k hk => by
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      exact .cons (fun st => collatz_call 1 0 10000 h1 k' { mode := m, fuel := k' + 1 }
          (by rcases hm with h | ⟨h1, _⟩; exact .inl h; exact .inr ⟨h1, by omega⟩) (by simp) st)
        (.cons (fun st => collatz_call 6 8 10000 h6 k' { mode := m, fuel := k' + 1 }
          (by rcases hm with h | ⟨h1, _⟩; exact .inl h; exact .inr ⟨h1, by omega⟩) (by simp; omega) st)
          (.cons (fun st => collatz_call 27 111 10000 h27 k' { mode := m, fuel := k' + 1 } hm (by simp; omega) st) .nil))⟩
  exact h

/-! ## 段階0の定理と同じ主張であることの確認

段階0（`RubyExamples.lean`）の fib.rb / gcd.rb の定理は、Ruby の AST を `GenFn` に持ち上げて、凍結済みの
`GenCodegenCorrect` から出していた。上の同名の定理は、持ち上げを使わずに新しい土台
（読める Lean のコードと `runDenote_correct`）から出したもの。主張（型）がちょうど同じことを `rfl` で確かめる。 -/

example : type_of% @FromRuby.fib_rb_cruby = type_of% @fib_rb_cruby := rfl
example : type_of% @FromRuby.fib_rb_spinel = type_of% @fib_rb_spinel := rfl
example : type_of% @FromRuby.fib_rb_spinel_overflow = type_of% @fib_rb_spinel_overflow := rfl
example : type_of% @FromRuby.fib_rb_program = type_of% @fib_rb_program := rfl
example : type_of% @FromRuby.gcd_rb_cruby = type_of% @gcd_rb_cruby := rfl
example : type_of% @FromRuby.gcd_rb_spinel = type_of% @gcd_rb_spinel := rfl
example : type_of% @FromRuby.gcd_rb_program = type_of% @gcd_rb_program := rfl

end SpinelSem.Balas
