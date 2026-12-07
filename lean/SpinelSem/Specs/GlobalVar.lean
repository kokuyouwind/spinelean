import SpinelSem.SpecSupport
import SpinelSem.FromRuby.GlobalVar
import SpinelSem.HeapLemmas
import SpinelSem.SymConstLemmas

/-!
# tests/programs/global_var.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`GlobalVar.Code.<メソッド名>`）と、
それが評価器と一致すること（`GlobalVar.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/GlobalVar.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.GlobalVar

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/global_var.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel GlobalVar.program =
      { stdout := "nil\n3\n3\n10\n10\n2\n[\"a\", \"b\"]\ntrue\n-7\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

open SpinelSem.FromRuby

/-! ### tick（`$count += 1`）

グローバル変数 `$count` は、隠れた定数 `$count` に入れた要素1つの配列（番地 `a`）の 0 番目に読み替える
（docs/decisions/2026-12-07-alias-gvar.md）。 -/

/-- **tick の仕様**: `$count` が n なら、`$count` を n + 1 にして n + 1 を返す。変わるのは `$count` の配列だけで、
出力・ローカル変数・ほかのヒープは変えない（Spinel モードでは n + 1 が int64 に収まる前提 `hfit`）。 -/
theorem tick_call (ms : Methods) (hf : ms.find? "tick" = some GlobalVar.«tick») (k : Nat) (c : Ctx) (st : St)
    {a : Nat} {n : Int} (hK : constGet st.heap "$count" = some (.ref "Array" a))
    (ha : arrGet st.heap a = some [.int n]) (hfit : Fits c.mode (n + 1)) :
    table ms (k + 1) "tick" [] c st = (.ok (.int (n + 1)), st.setHeap a (.arr [.int (n + 1)])) := by
  have h0 : Fits c.mode 0 := fits_of_nonneg (by omega) (by omega)
  have h1 : Fits c.mode 1 := fits_of_nonneg (by omega) (by omega)
  have hb := table_call (ms := ms) (k := k) (vs := []) (c := c) (st := st) hf rfl
    (st2 := { st with env := [], heap := st.heap.set a (.arr [.int (n + 1)]) }) (v := .int (n + 1)) ?_
  · rw [hb]; cases st; rfl
  rw [GlobalVar.Code.«tick_eq»]
  have hidx : arrIndex [.int n] 0 = .int n := by simp [arrIndex, normIndex]
  have hK' : constGet ({ st with env := [] } : St).heap "$count" = some (.ref "Array" a) := hK
  simp only [GlobalVar.Code.«tick», GlobalVar.«tick», List.zip, List.zipWith, RubyM.bind_run, bindO_ok, constM_run hK',
    lit_run h0, lit_run h1, dispatch_array, arr_index_run (st := { st with env := [] }) rfl ha, hidx, binop_int,
    evalBinOp_add hfit, liftE_ok]
  rw [arr_set_run (st := { st with env := [] }) (zs := [.int (n + 1)]) rfl ha (by simp [arrSet, normIndex])]
  rfl

end SpinelSem.Specs.GlobalVar
