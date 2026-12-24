import SpinelSem.SpecSupport
import SpinelSem.InstanceExecLemmas
import SpinelSem.BlockReturnLemmas
import SpinelSem.FromRuby.TankExec

/-!
# tests/programs/tank_exec.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`TankExec.Code.<メソッド名>`）と、
それが評価器と一致すること（`TankExec.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/TankExec.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.TankExec

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/tank_exec.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel TankExec.program =
      { stdout := "16\n-19\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### `instance_exec` に渡したブロックの中の self

`tank.instance_exec(k) { |x| @level * x + 1 }` のブロックは `filled` の中に書いてあるが、`@level` は受け手 `tank` のインスタンス変数を読む
（docs/decisions/2026-12-24-instance-exec.md）。

- `filled_run`: `filled(tank, k)` は、`tank` の `@level` の値を `v` とすると `v * k + 1` を返す
-/

/-- ブロックの本体 `@level * x + 1`。 -/
def fillBody : Expr := .binop .add (.binop .mul (.ivar "@level") (.var "x")) (.int 1)

/-- tank_exec.rb のトップレベルのメソッドの表。 -/
abbrev tankMs : Methods := [TankExec.«filled», TankExec.«__sr_instance_exec_1»]

/-- **`filled(tank, k)` は、受け手の `@level` に `k` を掛けて 1 を足した値を返す**。`tank` はどのクラスのオブジェクトでも、ほかにどんな
インスタンス変数を持っていてもよい。途中の値が Integer の範囲に収まること（CRuby モードではいつも成り立つ）。
ヒープの末尾にブロックの Proc を足すほかは、状態を変えない。 -/
theorem filled_run (n : Nat) (c : Ctx) (st : St) {cls : String} {a : Nat} {fs : List (String × Value)} (v k : Int)
    (ha : fieldsGet st.heap a = some fs) (hv : Env.lookup fs "@level" = .int v)
    (h1 : Fits c.mode (v * k)) (h2 : Fits c.mode (v * k + 1)) :
    ∃ h, table tankMs (n + 3) "filled" [.ref cls a, .int k] c st = (.ok (.int (v * k + 1)), { st with heap := st.heap ++ h }) := by
  let L := st.heap.length
  let E : Env := [("tank", .ref cls a), ("k", .int k)]
  let H : Heap := st.heap ++ [.proc false ["x"] fillBody []]
  have hlt : a < st.heap.length := by
    simp only [fieldsGet] at ha
    split at ha
    · rename_i h; exact (List.getElem?_eq_some_iff.mp h).1
    · cases ha
  have ha' : fieldsGet H a = some fs := by rw [fieldsGet_append hlt]; exact ha
  -- ブロックの本体: self は受け手
  have hbody : ∀ F : List Env, denote (table tankMs n) fillBody c
      { st with heap := H, frames := F, env := bindParams (rebindSelf (.ref cls a) []) ["x"] (yieldArgs ["x"] [.int k] H) } =
      (.ok (.int (v * k + 1)),
        { st with heap := H, frames := F, env := bindParams (rebindSelf (.ref cls a) []) ["x"] (yieldArgs ["x"] [.int k] H) }) := by
    intro F
    have h1' : Fits c.mode 1 := fits_of_le (by decide) (by decide)
    simp [fillBody, denote, rubym, ivar, ivarO_ref (r := a) (fs := fs), curRef, rebindSelf, bindParams, yieldArgs, Env.set, List.lookup, selfKey, ctorKey, ha', hv,
      binop_int, strDeref_int, evalBinOp_mul h1, evalBinOp_add h2, h1']
  -- 補助のメソッド `__sr_instance_exec_1`
  have hexec : table tankMs (n + 2) (procArgName "__sr_instance_exec_1") [.ref "Proc" L, .ref cls a, .int k] c { st with heap := H, env := E } =
      (.ok (.int (v * k + 1)), { st with heap := H, env := E }) := by
    rw [table_procArg_call (b := "k") rfl rfl rfl rfl rfl rfl rfl (by
      rw [TankExec.Code.«__sr_instance_exec_1_eq»]
      simp only [TankExec.Code.«__sr_instance_exec_1», rubym, var_run, Env.lookup, List.lookup]
      exact (dispatch_exec _ _ _ _).trans (table_exec_call rfl rfl rfl (by simp [H, L]) (hbody _)))]
  have hb : denote (table tankMs (n + 2)) TankExec.«filled».body c { st with env := ["tank", "k"].zip [.ref cls a, .int k] } =
      (.ok (.int (v * k + 1)), { st with heap := H, env := E }) := by
    rw [TankExec.Code.«filled_eq»]
    have hc : callProcM (table tankMs (n + 2)) "__sr_instance_exec_1" [.ref cls a, .int k] (.ref "Proc" L) true c { st with heap := H, env := E } =
        (.ok (.int (v * k + 1)), { st with heap := H, env := E }) := by
      rw [callProcM_run, hexec]; rfl
    exact hc
  exact ⟨[.proc false ["x"] fillBody []], by rw [table_call rfl rfl hb]⟩

end SpinelSem.Specs.TankExec
