import SpinelSem.SpecSupport
import SpinelSem.FromRuby.IntQueries
import SpinelSem.IntQueryLemmas
import SpinelSem.LogicLemmas

/-!
# tests/programs/int_queries.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`IntQueries.Code.<メソッド名>`）と、
それが評価器と一致すること（`IntQueries.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/IntQueries.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.IntQueries

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/int_queries.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel IntQueries.program =
      { stdout := "true\nfalse\n7\n8\n6\ntrue\ntrue\nnil\n2\n1\n1\n3\n-3\n-2\n1\n-2\nfalse\ntrue\n-7\n-6\n-8\ntrue\ntrue\nnil\n-3\n2\n-1\n-2\n2\n-1\n-1\n3\nfalse\nfalse\nnil\n1\n-1\ntrue\ntrue\nnil\n0\n0\n0\n0\n0\n0\n0\n0\n4\n3\n0\n-1\n0\n1\n9\n4\n-17\n-2\ndivided by 0\ndivided by 0\nTypeError\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

open SpinelSem.FromRuby

/-- 正の数で割る天井除算は、受け手が収まれば結果も収まる（0 との間にある）。 -/
theorem fits_ceildiv {m : IntMode} {n per : Int} (hn : Fits m n) (hp : 0 < per) : Fits m (-((-n).fdiv per)) := by
  rcases hn with h | ⟨h0, h1⟩
  · exact .inl h
  · refine .inr ?_
    have ⟨hlo, hhi⟩ := ceildiv_spec n per hp
    generalize -((-n).fdiv per) = q at hlo hhi
    simp only [int64Min, int64Max] at *
    constructor
    · by_cases hq : q < 0
      · have := Int.mul_nonpos_of_nonpos_of_nonneg (show q ≤ 0 by omega) (show (0 : Int) ≤ per - 1 by omega)
        rw [Int.mul_sub, Int.mul_one] at this
        omega
      · omega
    · by_cases hq : 0 < q
      · have := Int.mul_nonneg (show (0 : Int) ≤ q - 1 by omega) (show (0 : Int) ≤ per - 1 by omega)
        rw [Int.mul_sub, Int.mul_one] at this
        omega
      · omega

/-- **pages の仕様**: 正の `per` で `pages(n, per)` は、`(c - 1) * per < n ≤ c * per` を満たす c（n 個を per 個ずつ入れる箱の数）を返し、
状態を変えない（どちらのモードでも。Spinel モードでは n が int64 に収まる前提 `hn`）。 -/
theorem pages_call (ms : Methods) (hf : ms.find? "pages" = some IntQueries.«pages») (n per : Int) (k : Nat) (c : Ctx) (st : St)
    (hp : 0 < per) (hn : Fits c.mode n) :
    ∃ q, table ms (k + 1) "pages" [.int n, .int per] c st = (.ok (.int q), st) ∧ (q - 1) * per < n ∧ n ≤ q * per := by
  refine ⟨_, ?_, ceildiv_spec n per hp⟩
  refine table_call_pure { st with env := [("n", .int n), ("per", .int per)] } hf rfl ?_ rfl
  rw [IntQueries.Code.«pages_eq»]
  simp only [IntQueries.Code.«pages», IntQueries.«pages», List.zip, List.zipWith, RubyM.bind_run, var_run, Env.lookup, List.lookup, bindO_ok,
    show ("per" == "n") = false by decide, beq_self_eq_true]
  rw [dispatch_int (hb := by decide), evalSend_ceildiv (by omega) (fits_ceildiv hn hp)]
  rfl

/-- **sign_of の仕様**: `sign_of(x)` は x の符号（`Int.sign`）を返し、状態を変えない。 -/
theorem sign_of_call (ms : Methods) (hf : ms.find? "sign_of" = some IntQueries.«sign_of») (x : Int) (k : Nat) (c : Ctx)
    (st : St) :
    table ms (k + 1) "sign_of" [.int x] c st = (.ok (.int x.sign), st) := by
  refine table_call_pure { st with env := [("x", .int x)] } hf rfl ?_ rfl
  rw [IntQueries.Code.«sign_of_eq»]
  simp only [IntQueries.Code.«sign_of», IntQueries.«sign_of», List.zip, List.zipWith, RubyM.bind_run, var_run, Env.lookup, List.lookup, bindO_ok, beq_self_eq_true]
  rw [dispatch_int (hb := by decide), evalSend_positive]
  simp only [liftE_ok, bindO_ok, truthy_bool]
  by_cases hp : 0 < x
  · simp only [hp, decide_true, ite_true, lit_run (fits_of_nonneg (m := c.mode) (n := 1) (by omega) (by omega))]
    rw [Int.sign_eq_one_of_pos hp]
  · simp only [hp, decide_false, Bool.false_eq_true, ite_false, RubyM.bind_run, var_run, Env.lookup, List.lookup,
      beq_self_eq_true, bindO_ok]
    rw [dispatch_int (hb := by decide), evalSend_negative]
    simp only [liftE_ok, bindO_ok, truthy_bool]
    by_cases hn : x < 0
    · simp only [hn, decide_true, ite_true, lit_run (fits_of_le (m := c.mode) (n := -1) (by decide) (by decide))]
      rw [Int.sign_eq_neg_one_of_neg hn]
    · simp only [hn, decide_false, Bool.false_eq_true, ite_false, lit_run (fits_of_nonneg (m := c.mode) (n := 0) (by omega) (by omega))]
      rw [show x = 0 by omega]; rfl

/-- **or_default の仕様**: `or_default(x, d)` は x が 0 なら d、ほかは x を返し、状態を変えない。 -/
theorem or_default_call (ms : Methods) (hf : ms.find? "or_default" = some IntQueries.«or_default») (x : Int) (d : Value)
    (k : Nat) (c : Ctx) (st : St) :
    table ms (k + 1) "or_default" [.int x, d] c st = (.ok (if x = 0 then d else .int x), st) := by
  refine table_call_pure { st with env := [("x", .int x), ("d", d)] } hf rfl ?_ rfl
  rw [IntQueries.Code.«or_default_eq»]
  simp only [IntQueries.Code.«or_default», IntQueries.«or_default», List.zip, List.zipWith, orM_run, RubyM.bind_run, var_run, Env.lookup, List.lookup, bindO_ok,
    beq_self_eq_true]
  rw [dispatch_int (hb := by decide), evalSend_nonzero]
  by_cases hx : x = 0
  · simp [hx, liftE_ok, bindO_ok, Value.truthy, List.lookup]
  · simp [hx, liftE_ok, bindO_ok, Value.truthy]

/-- **div_mod_back の仕様**: 0 でない b で `div_mod_back(a, b)`（`a.div(b) * b + a.modulo(b)`）は a に戻り、状態を変えない
（Spinel モードでは途中の値 `a.div(b)`・`a.div(b) * b`・`a.modulo(b)` と a が int64 に収まる前提）。 -/
theorem div_mod_back_call (ms : Methods) (hf : ms.find? "div_mod_back" = some IntQueries.«div_mod_back») (a b : Int)
    (k : Nat) (c : Ctx) (st : St) (hb : b ≠ 0) (hq : Fits c.mode (a.fdiv b)) (hqb : Fits c.mode (a.fdiv b * b))
    (hr : Fits c.mode (a.fmod b)) (ha : Fits c.mode a) :
    table ms (k + 1) "div_mod_back" [.int a, .int b] c st = (.ok (.int a), st) := by
  refine table_call_pure { st with env := [("a", .int a), ("b", .int b)] } hf rfl ?_ rfl
  rw [IntQueries.Code.«div_mod_back_eq»]
  simp only [IntQueries.Code.«div_mod_back», IntQueries.«div_mod_back», List.zip, List.zipWith, RubyM.bind_run, var_run, Env.lookup, List.lookup, bindO_ok,
    show ("b" == "a") = false by decide, beq_self_eq_true]
  rw [dispatch_int (hb := by decide), evalSend_div hb hq]
  simp only [liftE_ok, bindO_ok, binop_int, evalBinOp_mul hqb, List.lookup,
    show ("b" == "a") = false by decide, beq_self_eq_true]
  rw [dispatch_int (hb := by decide), evalSend_modulo hb hr]
  simp only [liftE_ok, bindO_ok, Int.fdiv_mul_add_fmod a b, evalBinOp_add ((Int.fdiv_mul_add_fmod a b).symm ▸ ha)]

/-- **trunc_rem の仕様**: 0 でない b で `trunc_rem(a, b)` は 0 の方へ切り捨てる割り算の余り r を返し、状態を変えない。
r は 0 か a と同じ符号で、絶対値は b より小さい（どちらのモードでも。b が int64 に収まれば r も収まる）。 -/
theorem trunc_rem_call (ms : Methods) (hf : ms.find? "trunc_rem" = some IntQueries.«trunc_rem») (a b : Int) (k : Nat)
    (c : Ctx) (st : St) (hb : b ≠ 0) (hbf : Fits c.mode b) :
    ∃ r, table ms (k + 1) "trunc_rem" [.int a, .int b] c st = (.ok (.int r), st) ∧
      (0 ≤ a → 0 ≤ r) ∧ (a ≤ 0 → r ≤ 0) ∧ r.natAbs < b.natAbs := by
  have hr : Fits c.mode (a.tmod b) := by
    rcases hbf with h | ⟨h0, h1⟩
    · exact .inl h
    · refine .inr ?_
      have h3 := (tmod_sign a b hb).2.2
      simp only [int64Min, int64Max] at *
      omega
  refine ⟨_, ?_, tmod_sign a b hb⟩
  refine table_call_pure { st with env := [("a", .int a), ("b", .int b)] } hf rfl ?_ rfl
  rw [IntQueries.Code.«trunc_rem_eq»]
  simp only [IntQueries.Code.«trunc_rem», IntQueries.«trunc_rem», List.zip, List.zipWith, RubyM.bind_run, var_run, Env.lookup, List.lookup, bindO_ok,
    show ("b" == "a") = false by decide, beq_self_eq_true]
  rw [dispatch_int (hb := by decide), evalSend_remainder hb hr]
  rfl

end SpinelSem.Specs.IntQueries
