import SpinelSem.SpecSupport
import SpinelSem.FromRuby.RangeMinmaxN

/-!
# tests/programs/range_minmax_n.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`RangeMinmaxN.Code.<メソッド名>`）と、
それが評価器と一致すること（`RangeMinmaxN.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/RangeMinmaxN.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.RangeMinmaxN

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/range_minmax_n.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel RangeMinmaxN.program =
      { stdout := "[5, 4]\n[1, 2]\n[]\n3\n3\n10\n30\nArgumentError\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-- **引数のある `min`・`max` は Range の本体を呼ぶ**: Integer の Range に引数を1つ以上渡した `min`・`max` は、表のメソッド
`Range#min`・`Range#max`（`rangeMinM`・`rangeMaxM`）をレシーバを1つ目の引数にして呼ぶ（引数のない `min`・`max` は `dispatch_range`）。 -/
theorem dispatch_range_minmax_n (call : Callee) (a b : Int) (x : Bool) (f : String) (v : Value) (vs : List Value)
    (c : Ctx) (st : St) (hf : f = "min" ∨ f = "max") :
    dispatch call (.range a b x) f (v :: vs) c st = call (methodKey "Range" f) (.range a b x :: v :: vs) c st := by
  rcases hf with rfl | rfl <;> simp [dispatch, dispatchO]

end SpinelSem.Specs.RangeMinmaxN
