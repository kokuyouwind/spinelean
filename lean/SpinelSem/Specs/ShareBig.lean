import SpinelSem.SpecSupport
import SpinelSem.FromRuby.ShareBig
import SpinelSem.BignumLemmas
import SpinelSem.ErrinfoLemmas

/-!
# tests/programs/share_big.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`ShareBig.Code.<メソッド名>`）と、
それが評価器と一致すること（`ShareBig.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/ShareBig.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.ShareBig

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/share_big.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel ShareBig.program =
      { stdout := "4611686018427387904\n0\n-4\n6148914691236517205\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

open SpinelSem.FromRuby.ShareBig

variable {c : Ctx} {st : St}

/-- **`share(total, holders)` は、`total` が int64 に収まらないとき、`holders` が 0 なら 0、そうでなければ切り捨ての商**。
CRuby モードでも Spinel モードでも同じで、呼び出しの前後で状態は変わらない（例外は `rescue` が受け止める）。 -/
theorem share_call (k : Nat) (a b : Int) (ha : inInt64 a = false) :
    table [«share»] (k + 1) "share" [.int a, .int b] c st =
      (.ok (.int (if b = 0 then 0 else a.fdiv b)), st) := by
  have hl0 : ∀ s, lit 0 c s = (.ok (.int 0), s) := fun s => by cases h : c.mode <;> simp -implicitDefEqProofs [lit, liftE, evalLit, h]
  have hb : denote (table [«share»] k) «share».body c { st with env := [("total", .int a), ("holders", .int b)] } =
      (.ok (.int (if b = 0 then 0 else a.fdiv b)), { st with env := [("total", .int a), ("holders", .int b)] }) := by
    rw [Code.share_eq]
    unfold Code.«share»
    by_cases h : b = 0
    · subst h
      have hd : evalBinOp c.mode .div (.int a) (.int 0) = .error (.exc "ZeroDivisionError" "divided by 0") := rfl
      have hs : rescueSelect st.heap "ZeroDivisionError" [{ classes := ["ZeroDivisionError"], var := none }] = some (0, none) := by
        have := classAncestorsH_reserved st.heap "ZeroDivisionError" "ZeroDivisionError" (by decide) (by decide)
        simp only [rescueSelect, RescueArm.catches, List.isEmpty_cons, List.any_cons, this, Bool.true_or, ite_true, Bool.false_eq_true, ite_false]
      simp [rubym, rescueM, rescueO, pickM, binop, binopO, liftE, hd, hs, hl0, List.lookup]
    · simp [rubym, rescueM, rescueO, binop, binopO, liftE, evalBinOp_div_big h (.inl ha), h, List.lookup]
  rw [table_call (m := «share») rfl rfl hb]

/-- 等分した分を人数分集めても総量を超えず、1つずつ増やすと総量を超える。 -/
theorem share_fair (k : Nat) (a b : Int) (ha : inInt64 a = false) (hb : 0 < b) :
    ∃ q, table [«share»] (k + 1) "share" [.int a, .int b] c st = (.ok (.int q), st) ∧ b * q ≤ a ∧ a < b * (q + 1) := by
  refine ⟨a.fdiv b, by rw [share_call k a b ha, if_neg (by omega)], ?_, ?_⟩
  · rw [Int.fdiv_eq_ediv_of_nonneg _ (by omega)]; exact Int.mul_ediv_self_le (by omega)
  · rw [Int.fdiv_eq_ediv_of_nonneg _ (by omega), Int.mul_comm]; exact Int.lt_ediv_add_one_mul_self a hb

end SpinelSem.Specs.ShareBig
