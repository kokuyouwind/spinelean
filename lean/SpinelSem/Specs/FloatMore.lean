import SpinelSem.SpecSupport
import SpinelSem.FromRuby.FloatMore
import SpinelSem.FloatMoreLemmas

/-!
# tests/programs/float_more.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`FloatMore.Code.<メソッド名>`）と、
それが評価器と一致すること（`FloatMore.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/FloatMore.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.FloatMore

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/float_more.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel FloatMore.program =
      { stdout := "1.0\n0.0\n0.75\n2.0\n3\nA\nB\nC\n3/4\n-5/2\n3602879701896397/36028797018963968\n1000000000000000000/1\n0\n1\nInfinity\n1\n1\ntrue\nfalse\ntrue\nfalse\ntrue\nfalse\n2.5\n2.5\n-2.5\n0\n0\ntrue\n0\n3.141592653589793\n3.141592653589793\nNaN\n3.14\n-3.14\n-0.0\n2.68\n2.6\n2.7\n-2.67\nArgumentError\nArgumentError\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

open SpinelSem.FromRuby

/-- **ratio の仕様**: `ratio(x)`（`x.clamp(0.0, 1.0)`）は、NaN でない x について、x が 0.0 より小さければ 0.0、
1.0 より大きければ 1.0、ほかは x そのものを返し、状態を変えない（どちらのモードでも）。x が 0.0 と等しい（`-0.0` を含む）ときは
x そのもの（`(-0.0).clamp(0.0, 1.0)` は `-0.0`）。 -/
theorem ratio_call (ms : Methods) (hf : ms.find? "ratio" = some FloatMore.«ratio») (x : Float.Model) {o1 o2 : Ordering}
    (h1 : cmpFloat x (floatLit 0 (-1)) = some o1) (h2 : cmpFloat x (floatLit 10 (-1)) = some o2) (k : Nat) (c : Ctx)
    (st : St) :
    table ms (k + 1) "ratio" [.float x] c st =
      (.ok (if o1 = .lt then .float (floatLit 0 (-1)) else if o1 ≠ .eq ∧ o2 = .gt then .float (floatLit 10 (-1))
        else .float x), st) := by
  refine table_call_pure { st with env := [("x", .float x)] } hf rfl ?_ rfl
  rw [FloatMore.Code.«ratio_eq»]
  simp only [FloatMore.Code.«ratio», FloatMore.«ratio», List.zip, List.zipWith, RubyM.bind_run, var_run, Env.lookup,
    List.lookup, bindO_ok, beq_self_eq_true, floatLitM_run]
  rw [dispatch_float (hb := by decide), evalSend_float_clamp (o0 := .lt) (by decide +kernel) (by decide) h1 h2]
  rfl

end SpinelSem.Specs.FloatMore
