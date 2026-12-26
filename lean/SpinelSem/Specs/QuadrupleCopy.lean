import SpinelSem.SpecSupport
import SpinelSem.FromRuby.QuadrupleCopy
import SpinelSem.ProcLemmas

/-!
# tests/programs/quadruple_copy.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`QuadrupleCopy.Code.<メソッド名>`）と、
それが評価器と一致すること（`QuadrupleCopy.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/QuadrupleCopy.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.QuadrupleCopy

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/quadruple_copy.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel QuadrupleCopy.program =
      { stdout := "20\n-12\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### 写した Proc を呼ぶ `quadruple`

`double.dup` は、CRuby では別のオブジェクトだが、呼ぶともとの Proc と同じに動く。意味論では、同じ Proc をそのまま使う
（`harness/source_rewrite_copies.rb`）。別のオブジェクトだと尋ねる `copy.equal?(double)` は、文面から決まる答えに置き換える
（`harness/source_rewrite_proc_same.rb`、docs/decisions/2026-12-25-self-redefine.md）。

- `copy_proc`: Proc の写しを作る関数は、受け取った Proc を返し、状態を変えない
- `quadruple_spec`: `quadruple(x)` は `x * 2 * 2` を返す。`return 0` には着かない

前提: Spinel モードでは、途中の `x * 2` と結果が int64 に収まる。
-/

/-- quadruple_copy.rb のメソッド表。 -/
abbrev methods : Methods := [QuadrupleCopy.«quadruple», QuadrupleCopy.«__sr_dup_of»]

theorem proc_isA (H : Heap) (p : Nat) :
    isAVH H (.ref "Proc" p) "Proc" = true ∧ isAVH H (.ref "Proc" p) "NilClass" = false ∧ isAVH H (.ref "Proc" p) "TrueClass" = false ∧
      isAVH H (.ref "Proc" p) "FalseClass" = false ∧ isAVH H (.ref "Proc" p) "Numeric" = false ∧ isAVH H (.ref "Proc" p) "Symbol" = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Proc の写しを作る関数は、受け取った Proc を返す**。状態は変えない。 -/
theorem copy_proc (p : Nat) (k : Nat) (c : Ctx) (st : St) :
    table methods (k + 1) "__sr_dup_of" [.ref "Proc" p] c st = (.ok (.ref "Proc" p), st) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := proc_isA st.heap p
  refine table_call_ret (m := QuadrupleCopy.«__sr_dup_of») (st2 := { st with env := [("x", .ref "Proc" p)] }) rfl rfl ?_
  show denote (table methods k) QuadrupleCopy.«__sr_dup_of».body c { st with env := [("x", .ref "Proc" p)] } = _
  rw [QuadrupleCopy.Code.«__sr_dup_of_eq»]
  simp [QuadrupleCopy.Code.«__sr_dup_of», rubym, orM, Env.lookup, List.lookup, isAM, h1, h2, h3, h4, h5, h6, returnM]
  rfl

/-- `proc { |a| a * 2 }` の本体。 -/
def doubleBody : Expr := .binop .mul (.var "a") (.int 2)

/-- `a * 2` の Proc を整数で呼ぶと、2倍を返す。状態は変えない。 -/
theorem double_call (p : Nat) (x : Int) (k : Nat) (c : Ctx) (st : St) (hp : st.heap[p]? = some (.proc false ["a"] doubleBody []))
    (h : Fits c.mode (x * 2)) : table methods (k + 1) procCallName [.ref "Proc" p, .int x] c st = (.ok (.int (x * 2)), st) := by
  have hc : Fits c.mode 2 := fits_of_le (by decide) (by decide)
  have hb : denote (table methods k) doubleBody c { st with env := bindParams [] ["a"] (yieldArgs ["a"] [.int x] st.heap) } =
      (.ok (.int (x * 2)), { st with env := [("a", .int x)] }) := by
    simp [doubleBody, denote, rubym, bindParams, yieldArgs, Env.set, Env.lookup_cons, lit_run hc, evalBinOp_mul h]
  rw [table_proc_call rfl rfl rfl hp hb]

/-- **`quadruple(x)` は `x * 2 * 2` を返す**。ヒープに Proc を1つ置くほかは、状態を変えない。 -/
theorem quadruple_spec (x : Int) (k : Nat) (c : Ctx) (st : St) (h1 : Fits c.mode (x * 2)) (h2 : Fits c.mode (x * 2 * 2)) :
    table methods (k + 2) "quadruple" [.int x] c st =
      (.ok (.int (x * 2 * 2)), { st with heap := st.heap ++ [.proc false ["a"] doubleBody []] }) := by
  let P : Value := .ref "Proc" st.heap.length
  let H : Heap := st.heap ++ [.proc false ["a"] doubleBody []]
  let env : Env := [("copy", P), ("double", P), ("x", .int x)]
  have hp : H[st.heap.length]? = some (.proc false ["a"] doubleBody []) := by simp [H]
  refine table_call (m := QuadrupleCopy.«quadruple») (st2 := { st with env := env, heap := H }) rfl rfl ?_
  show denote (table methods (k + 1)) QuadrupleCopy.«quadruple».body c { st with env := [("x", .int x)] } = _
  rw [QuadrupleCopy.Code.«quadruple_eq»]
  have hmk : procM false ["a"] [] doubleBody c { st with env := [("x", .int x)] } = (.ok P, { st with env := [("x", .int x)], heap := H }) := by
    simp [procM, procLitO, ensureCells, procEnv, allocO, List.lookup, selfKey, ctorKey, homeKey, H, P]
  have hc := copy_proc st.heap.length k c { st with env := [("double", P), ("x", .int x)], heap := H }
  have hd1 := double_call st.heap.length x k c { st with env := env, heap := H } hp h1
  have hd2 := double_call st.heap.length (x * 2) k c { st with env := env, heap := H } hp h2
  simp only [QuadrupleCopy.Code.«quadruple», show procM false ["a"] [] (.binop .mul (.var "a") (.int 2)) = procM false ["a"] [] doubleBody from rfl]
  simp [rubym, andM, hmk, Env.lookup, Env.set, List.lookup, isAM, (proc_isA H st.heap.length).2.1, dispatch_proc, hc, hd1, hd2, P, H, env] at *

end SpinelSem.Specs.QuadrupleCopy
