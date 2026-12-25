import SpinelSem.SpecSupport
import SpinelSem.FromRuby.ThenPrice

/-!
# tests/programs/then_price.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`ThenPrice.Code.<メソッド名>`）と、
それが評価器と一致すること（`ThenPrice.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/ThenPrice.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.ThenPrice

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/then_price.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel ThenPrice.program =
      { stdout := "220\n110\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### 組み込みの then と、自作の then

`v.then { … }` は、`v` が `Coupon` なら `Coupon#then` にブロックを渡し、ほかの値なら組み込みの `then` を呼ぶ
（`harness/ast_block_pass.rb`、docs/decisions/2026-12-25-block-passing.md）。

- `with_tax_int`: 整数 `n` を渡すと `n + n / 10`（割り算は切り下げ）を返す。`Coupon#then` は動かず、出力もしない

前提: Spinel モードでは、足した結果が int64 に収まる。
-/

/-- `n` に1割を足した額。 -/
def withTax (n : Int) : Int := n + n.fdiv 10

/-- `def with_tax` の後のメソッド表。 -/
abbrev methods : Methods := ThenPrice.«with_tax» :: ThenPrice.«Coupon».methodsIn []

theorem int_not_coupon (H : Heap) (n : Int) : isAVH H (.int n) "Coupon" = false := by
  have h : ∀ k, (ancestorsH H k "Integer").contains "Coupon" = false := by
    intro k; cases k with
    | zero => rfl
    | succ k => rfl
  exact h H.length


/-- **整数を渡した `with_tax(n)` は、組み込みの `then` を呼んで `n + n / 10` を返す**（配列を2つ作るほかは、状態を変えない）。 -/
theorem with_tax_int (n : Int) (k : Nat) (c : Ctx) (st : St) (hk : 2 ≤ c.fuel) (hd : Fits c.mode (n.fdiv 10)) (h : Fits c.mode (withTax n)) :
    table methods (k + 1) "with_tax" [.int n] c st =
      (.ok (.int (withTax n)), { st with heap := st.heap ++ [.arr [.int n], .arr [.int (withTax n)]] }) := by
  obtain ⟨f, hf⟩ : ∃ f, c.fuel = f + 2 := ⟨c.fuel - 2, by omega⟩
  refine table_call (m := ThenPrice.«with_tax»)
    (st2 := { st with env := [("%bp1r", .int n), ("v", .int n)], heap := st.heap ++ [.arr [.int n], .arr [.int (withTax n)]] })
    (by rfl) rfl ?_
  show denote (table methods k) ThenPrice.«with_tax».body c { st with env := [("v", .int n)] } = _
  rw [ThenPrice.Code.«with_tax_eq»]
  simp [ThenPrice.Code.«with_tax», rubym, Env.lookup, Env.set, List.lookup, isAM, int_not_coupon, arrLit, allocO, sendBlock_array, blockSendO, hf, blockM, Block.run, blockO,
    withTax, blockLoop, arrNext, bindParams, restoreVars, strDeref, evalBinOp_div (by decide) hd, evalBinOp_add (show Fits c.mode (n + n.fdiv 10) from h)]
  rw [dispatch_array, arr_index_run rfl (ys := [.int (n + n.fdiv 10)]) (by simp [arrGet])]
  rfl

end SpinelSem.Specs.ThenPrice
