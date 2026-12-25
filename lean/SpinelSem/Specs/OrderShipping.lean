import SpinelSem.SpecSupport
import SpinelSem.FromRuby.OrderShipping

/-!
# tests/programs/order_shipping.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`OrderShipping.Code.<メソッド名>`）と、
それが評価器と一致すること（`OrderShipping.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/OrderShipping.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.OrderShipping

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/order_shipping.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel OrderShipping.program =
      { stdout := "1800\n5599\n5000\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-- 送料: 小計が 5000 以上なら 0、そうでなければ 600。 -/
def fee (yen : Int) : Int := if 5000 ≤ yen then 0 else 600

/-- 関数の表に、2つのファイルで定義したメソッドがある。 -/
structure Defs (ms : Methods) : Prop where
  shipping_fee : ms.find? "shipping_fee" = some OrderShipping.shipping_fee
  order_total : ms.find? "order_total" = some OrderShipping.order_total

variable {ms : Methods} (hd : Defs ms) (k : Nat) (c : Ctx) (st : St)

include hd in
/-- **shipping_fee の仕様**（`order_shipping/shipping.rb`）: 送料は `fee` のとおり。何も変えない。
前提: 定数 `FREE_FROM` が 5000 のままであること。 -/
theorem shipping_fee_call (yen : Int) (hc : constGet st.heap "FREE_FROM" = some (.int 5000)) :
    table ms (k + 1) "shipping_fee" [.int yen] c st = (.ok (.int (fee yen)), st) := by
  let S : St := { st with env := [("subtotal", .int yen)] }
  rw [table_call (st2 := S) hd.shipping_fee rfl ?_]
  rw [OrderShipping.Code.shipping_fee_eq]
  have hz : OrderShipping.shipping_fee.params.zip [Value.int yen] = [("subtotal", .int yen)] := rfl
  by_cases h : 5000 ≤ yen <;>
    simp [OrderShipping.Code.shipping_fee, S, hz, rubym, constM, constO, hc, fee, h, evalBinOp_ge]

include hd in
/-- **order_total の仕様**（`order_shipping.rb`）: 小計に送料を足す。
前提: Spinel モードでは、小計と送料の和が int64 に収まること。 -/
theorem order_total_call (yen : Int) (hc : constGet st.heap "FREE_FROM" = some (.int 5000)) (hs : Fits c.mode (yen + fee yen)) :
    table ms (k + 2) "order_total" [.int yen] c st = (.ok (.int (yen + fee yen)), st) := by
  let S : St := { st with env := [("subtotal", .int yen)] }
  rw [table_call (st2 := S) hd.order_total rfl ?_]
  rw [OrderShipping.Code.order_total_eq]
  have hz : OrderShipping.order_total.params.zip [Value.int yen] = [("subtotal", .int yen)] := rfl
  have hf := shipping_fee_call hd k c S yen hc
  simp [OrderShipping.Code.order_total, S, hz, rubym, hf, evalBinOp_add hs]

/-- **送料無料**: 小計が 5000 以上なら、合計は小計と同じ。 -/
theorem free_shipping {yen : Int} (h : 5000 ≤ yen) : yen + fee yen = yen := by simp [fee, h]

/-- 小計が 4401 から 4999 のときは、5000 まで買い足したほうが合計が安い。 -/
theorem cheaper_to_add {yen : Int} (h0 : 4400 < yen) (h1 : yen < 5000) : 5000 + fee 5000 < yen + fee yen := by
  have : ¬ 5000 ≤ yen := by omega
  simp [fee, this]
  omega

end SpinelSem.Specs.OrderShipping
