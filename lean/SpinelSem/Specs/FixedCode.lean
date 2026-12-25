import SpinelSem.SpecSupport
import SpinelSem.FromRuby.FixedCode

/-!
# tests/programs/fixed_code.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`FixedCode.Code.<メソッド名>`）と、
それが評価器と一致すること（`FixedCode.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/FixedCode.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.FixedCode

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/fixed_code.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel FixedCode.program =
      { stdout := "10\n3\n\"constant\"\nnil\n\"method\"\n\"nil\"\n\"assignment\"\n\"method\"\n[\"instance-variable\", nil, \"method\", nil]\n\"method\"\nnil\nnil\n\"yield\"\n10\n0\n\"instance-variable\"\n\"a-b2\"\n\"a-b2\"\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

end SpinelSem.Specs.FixedCode
