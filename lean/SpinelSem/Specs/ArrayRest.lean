import SpinelSem.SpecSupport
import SpinelSem.FromRuby.ArrayRest

/-!
# tests/programs/array_rest.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`ArrayRest.Code.<メソッド名>`）と、
それが評価器と一致すること（`ArrayRest.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/ArrayRest.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.ArrayRest

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/array_rest.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel ArrayRest.program =
      { stdout := "[6, 8, 10, 18, 12]\n[0, 1, 4, 9, 16]\n[1, 2, 0, 0, 0]\n-1\n[9, 6, 5, 4, 3, 2, -1, -1]\ntrue\nfalse\ntrue\ntrue\n[3, 6, 4]\n[1, 4, 5]\n[1, 7, 7]\n[1, -1, -2]\n[3, -1, 4, -1, 5, 9, 2, 6]\nindex 8 outside of array bounds: -8...8\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

end SpinelSem.Specs.ArrayRest
