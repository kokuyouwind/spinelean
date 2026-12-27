import SpinelSem.SpecSupport
import SpinelSem.SymConstLemmas
import SpinelSem.FromRuby.VolumeCeiling

/-!
# tests/programs/volume_ceiling.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`VolumeCeiling.Code.<メソッド名>`）と、
それが評価器と一致すること（`VolumeCeiling.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/VolumeCeiling.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.VolumeCeiling

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/volume_ceiling.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel VolumeCeiling.program =
      { stdout := "100\n7\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
組み込みの `Integer` に足した定数 `CEILING` と関数 `Integer.capped` は、読む前の書き換え（docs/decisions/2026-12-27-core-reopen-forms.md）で
トップレベルの定数と関数になる。どんな整数を渡しても上限を超えないことを、数を決めずに示す。
-/

/-- **`Integer.capped(n)` は、n と 100 の小さいほうを返し、状態を変えない。** 前提は、定数 `CEILING` が 100 であること。 -/
theorem capped_call (ms : Methods) (hf : ms.find? "__sr_Integer_c_capped" = some VolumeCeiling.«__sr_Integer_c_capped») (n : Int) (k : Nat) (c : Ctx) (st : St)
    (hc : constGet st.heap "Integer__sr_k_CEILING" = some (.int 100)) :
    table ms (k + 1) "__sr_Integer_c_capped" [.int n] c st = (.ok (.int (min n 100)), st) := by
  refine table_call_pure { st with env := [("n", .int n)] } hf rfl ?_ rfl
  rw [VolumeCeiling.Code.«__sr_Integer_c_capped_eq», VolumeCeiling.Code.«__sr_Integer_c_capped»]
  have hr := constM_run (c := c) (st := { st with env := [("n", .int n)] }) hc
  by_cases h : 100 < n
  · have hm : min n 100 = 100 := by omega
    simp [hr, h, hm, VolumeCeiling.«__sr_Integer_c_capped», rubym, Env.lookup_cons, RubyM.ite_run]
  · have hm : min n 100 = n := by omega
    simp [hr, h, hm, VolumeCeiling.«__sr_Integer_c_capped», rubym, Env.lookup_cons, RubyM.ite_run]

/-- **`volume(n)` の結果は、どんな整数 n でも 100 を超えない。** -/
theorem volume_call (n : Int) (k : Nat) (c : Ctx) (st : St) (hc : constGet st.heap "Integer__sr_k_CEILING" = some (.int 100)) :
    ∃ v : Int, table [VolumeCeiling.«__sr_Integer_c_capped», VolumeCeiling.«volume»] (k + 2) "volume" [.int n] c st = (.ok (.int v), st) ∧ v = min n 100 ∧ v ≤ 100 := by
  refine ⟨min n 100, ?_, rfl, by omega⟩
  refine table_call_pure { st with env := [("n", .int n)] } (by rfl) rfl ?_ rfl
  rw [VolumeCeiling.Code.«volume_eq», VolumeCeiling.Code.«volume»]
  simp [VolumeCeiling.«volume», rubym, Env.lookup_cons]
  exact capped_call _ rfl n k c _ hc

end SpinelSem.Specs.VolumeCeiling
