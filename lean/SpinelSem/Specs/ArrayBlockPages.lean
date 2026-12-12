import SpinelSem.SpecSupport
import SpinelSem.FromRuby.ArrayBlockPages

/-!
# tests/programs/array_block_pages.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`ArrayBlockPages.Code.<メソッド名>`）と、
それが評価器と一致すること（`ArrayBlockPages.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/ArrayBlockPages.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.ArrayBlockPages

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/array_block_pages.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel ArrayBlockPages.program =
      { stdout := "[7, 3, 9, 3, 11]\n[7, 3, 9, 3, 11]\nnil\n[2, 4]\n[5, 2, 1]\n[5, 2, 1]\n[1]\n[1]\n0:10 1:20 2:30 \n[3, 2, 1]\n[3, 2, 1]\n3\n[1, 2, 3]\n[1, 2, 3]\n2\n7\n5\n3\n4\n0\n[1, 3, 4, 5]\n12 13 21 23 31 32 \n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

end SpinelSem.Specs.ArrayBlockPages
