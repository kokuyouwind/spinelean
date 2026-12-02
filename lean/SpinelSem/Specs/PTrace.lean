import SpinelSem.SpecSupport
import SpinelSem.FromRuby.PTrace
import SpinelSem.PLemmas

/-!
# tests/programs/p_trace.rb の定理

`bin/balas add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`PTrace.Code.<メソッド名>`）と、
それが評価器と一致すること（`PTrace.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/PTrace.lean` にある。
書き方は docs/balas-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/balas specs` が Ruby のファイルと一致するか確かめ、`bin/balas specs --update` が作り直す。
-/

namespace SpinelSem.Specs.PTrace

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/p_trace.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel PTrace.program =
      { stdout := "1\n3\n6\n10\n10\n1\n3\n\"tri\"\n3\n2\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

set_option linter.unusedSimpArgs false

/-- 1 + 2 + ... + n。 -/
def triSpec : Nat → Nat
  | 0 => 0
  | n + 1 => (n + 1) + triSpec n

/-- `tri(n)` が `p` で出す行（改行つき。出力は新しい行が先頭の並びで持つので、`triSpec n` の行が先頭）。 -/
def triOut : Nat → List String
  | 0 => []
  | n + 1 => (toString ((triSpec (n + 1) : Nat) : Int) ++ "\n") :: triOut n

theorem triSpec_le (n : Nat) : triSpec n ≤ n * n := by
  induction n with
  | zero => simp [triSpec]
  | succ n ih => simp only [triSpec]; rw [Nat.succ_mul, Nat.mul_succ]; omega

theorem two_mul_triSpec (n : Nat) : 2 * triSpec n = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [triSpec]
    rw [Nat.mul_add, ih, Nat.mul_comm 2 (n + 1), Nat.mul_comm n (n + 1), ← Nat.mul_add]
    congr 1; omega

/-- **`tri(n)` の仕様**: 値は `triSpec n`（= n(n+1)/2）で、途中の和 `triSpec 1, ..., triSpec n` を小さい方から1行ずつ出す。
ほかの状態（ローカル変数・ヒープ）は変えない。Spinel モードでは n ≤ 10⁶（途中の和が int64 に収まる）を前提にする。 -/
theorem tri_call (m : IntMode) (n : Nat) (hn : m = .cruby ∨ n ≤ 1000000) (k : Nat) (hk : n + 1 ≤ k)
    (c : Ctx) (hc : c.mode = m) (st : St) :
    table [PTrace.«tri»] k "tri" [.int n] c st =
      (.ok (.int (triSpec n)), { st with out := triOut n ++ st.out }) := by
  induction n generalizing k st with
  | zero => ?_
  | succ n ih => ?_
  all_goals
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hf : ∀ z : Int, 0 ≤ z → z ≤ 9223372036854775807 → Fits c.mode z := fun z h0 h1 => fits_of_nonneg h0 h1
    have hp : PTrace.«tri».params = ["n"] := rfl
  · have hb : denote (table [PTrace.«tri»] k) PTrace.«tri».body c
        { st with env := PTrace.«tri».params.zip [.int ((0 : Nat) : Int)] } =
        (.ok (.int (triSpec 0)), { st with env := [("n", .int ((0 : Nat) : Int))] }) := by
      rw [PTrace.Code.tri_eq]
      simp [PTrace.Code.tri, hp, RubyM.bind_run, var_run, Env.lookup, lit_run (hf 0 (by omega) (by omega)),
        binop_int, binop_str, binop_float, binop_bool, binop_nil, binop_ref_nil, binop_r_nil, binop_r_int, evalBinOp_eq, liftE_ok, truthy_bool, triSpec]
    rw [table_call rfl rfl hb]
    cases st; rfl
  · have hle : triSpec (n + 1) ≤ 1000001 * 1000001 ∨ m = .cruby := by
      rcases hn with h | h
      · exact .inr h
      · exact .inl (Nat.le_trans (triSpec_le _) (Nat.mul_le_mul (by omega) (by omega)))
    have hfm : ∀ z : Int, 0 ≤ z → z ≤ triSpec (n + 1) → Fits c.mode z := fun z h0 h1 =>
      fits_of_or (by rw [hc]; rcases hle with h | h; exact .inr ⟨h0, by omega⟩; exact .inl h)
    have ihn := ih (by rcases hn with h | h; exact .inl h; exact .inr (by omega)) k (by omega)
      { st with env := [("n", .int ((n + 1 : Nat) : Int))] }
    have e1 : ((n + 1 : Nat) : Int) - 1 = ((n : Nat) : Int) := by omega
    have hsum : ((n + 1 : Nat) : Int) + ((triSpec n : Nat) : Int) = ((triSpec (n + 1) : Nat) : Int) := by
      simp only [triSpec]; omega
    have hb : denote (table [PTrace.«tri»] k) PTrace.«tri».body c
        { st with env := PTrace.«tri».params.zip [.int ((n + 1 : Nat) : Int)] } =
        (.ok (.int (triSpec (n + 1))),
          { st with env := [("n", .int ((n + 1 : Nat) : Int))], out := triOut (n + 1) ++ st.out }) := by
      rw [PTrace.Code.tri_eq]
      simp only [PTrace.Code.tri, hp, RubyM.bind_run, var_run, Env.lookup, List.zip, List.zipWith, List.lookup,
        beq_self_eq_true, bindO_ok, lit_run (hf 0 (by omega) (by omega)), lit_run (hf 1 (by omega) (by omega)),
        binop_int, binop_str, binop_float, binop_bool, binop_nil, binop_ref_nil, binop_r_nil, binop_r_int, evalBinOp_eq, liftE_ok, truthy_bool, show ¬ (((n + 1 : Nat) : Int) = 0) by omega, decide_false,
        Bool.false_eq_true, ite_false,
        evalBinOp_sub (hfm (((n + 1 : Nat) : Int) - 1) (by omega) (by simp only [triSpec]; omega)), e1, ihn,
        evalBinOp_add (hfm (((n + 1 : Nat) : Int) + ((triSpec n : Nat) : Int)) (by omega) (Int.le_of_eq hsum)), hsum,
        pM_int_run, triOut, List.cons_append]
    rw [table_call rfl rfl hb]

/-- **p_trace.rb の `tri` は、CRuby モードではどんな n でも、Spinel モードでは n ≤ 10⁶ なら、`tri(n)` の値として
1 + 2 + ... + n = n(n+1)/2 を返す**（`p` は途中の和を出すだけで、値を変えない）。 -/
theorem tri_value (m : IntMode) (n : Nat) (hn : m = .cruby ∨ n ≤ 1000000) (c : Ctx) (hc : c.mode = m) (st : St) :
    ∃ v st', table [PTrace.«tri»] (n + 1) "tri" [.int n] c st = (.ok (.int v), st') ∧ 2 * v = n * (n + 1) ∧
      st'.out = triOut n ++ st.out ∧ st'.heap = st.heap := by
  refine ⟨triSpec n, _, tri_call m n hn (n + 1) (by omega) c hc st, ?_, rfl, rfl⟩
  exact_mod_cast two_mul_triSpec n

end SpinelSem.Specs.PTrace
