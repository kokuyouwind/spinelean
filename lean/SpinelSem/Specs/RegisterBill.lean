import SpinelSem.SpecSupport
import SpinelSem.FromRuby.RegisterBill
import SpinelSem.ChunkPLemmas

/-!
# tests/programs/register_bill.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`RegisterBill.Code.<メソッド名>`）と、
それが評価器と一致すること（`RegisterBill.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/RegisterBill.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.RegisterBill

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/register_bill.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel RegisterBill.program =
      { stdout := "350\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### `&rule` をクラスの関数に渡す `bill`

`Register.charge(price, count, &rule)` は、`rule` が nil ならブロックを渡さずに、Proc ならブロックにして呼ぶ
（`harness/ast_block_pass.rb`、docs/decisions/2026-12-25-misfit-calls.md）。

- `charge_no_block`: ブロックなしで呼んだ `Register.charge` は、どの整数でも LocalJumpError になる
- `bill_no_block`: ブロックを渡さない `bill` は、`Register.charge` の LocalJumpError で止まる。`@fee` は読まない

前提: Spinel モードでは、掛けた結果が int64 に収まる（収まらなければ、先に桁あふれで止まる）。
-/

/-- `def self.charge` を持つメソッド表。 -/
abbrev methods : Methods := RegisterBill.«Shop».methodsIn [] ++ RegisterBill.«Register».methodsIn []

/-- ブロックのない `yield` の例外。 -/
abbrev noBlock : Error := .exc "LocalJumpError" "no block given (yield)"

/-- **ブロックなしの `Register.charge(price, count)` は LocalJumpError になる**。出力はしない。 -/
theorem charge_no_block (price count : Int) (k : Nat) (c : Ctx) (st : St) (h : Fits c.mode (price * count)) :
    ∃ st', table methods (k + 1) "Register.charge" [.int price, .int count] c st = (.error noBlock, st') ∧ st'.out = st.out := by
  have hb : denote (table methods k) RegisterBill.Register.«self.charge».body c
      { st with env := [("price", .int price), ("count", .int count)] } =
      (.error noBlock, { st with env := [("price", .int price), ("count", .int count)], heap := st.heap ++ [.arr [.int (price * count)]] }) := by
    rw [RegisterBill.Code.Register.«self.charge_eq»]
    simp [RegisterBill.Code.Register.«self.charge», rubym, Env.lookup, List.lookup, evalBinOp_mul h, blockGivenM, raiseCM, arrLit, allocO, blockMarker, raiseCE]
  exact ⟨_, table_call_error (m := { RegisterBill.Register.«self.charge» with name := "Register.charge" }) (by with_unfolding_all rfl) rfl hb, rfl⟩

/-- **ブロックを渡さない `bill(price, count)` は、`Register.charge` の LocalJumpError で止まる**。出力はしない。`rule` が nil のときの本体。 -/
theorem bill_no_block (price count : Int) (k : Nat) (c : Ctx) (st : St) (h : Fits c.mode (price * count))
    (he : st.env = [("price", .int price), ("count", .int count), ("rule", .nil)]) :
    ∃ st', RegisterBill.Code.Shop.«bill» (table methods (k + 1)) c st = (.error noBlock, st') ∧ st'.out = st.out := by
  obtain ⟨st', hc, ho⟩ := charge_no_block price count k c
    { st with env := [("%bp1k", .nil), ("%bp1a1", .int count), ("%bp1a0", .int price), ("price", .int price), ("count", .int count), ("rule", .nil)] } h
  refine ⟨st', ?_, ho⟩
  simp [RegisterBill.Code.Shop.«bill», rubym, Env.lookup, Env.set, List.lookup, isAM, he, hc, isAVH_nil_nil]

end SpinelSem.Specs.RegisterBill
