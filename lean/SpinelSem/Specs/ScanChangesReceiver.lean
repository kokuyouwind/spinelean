import SpinelSem.SpecSupport
import SpinelSem.FromRuby.ScanChangesReceiver

/-!
# tests/programs/scan_changes_receiver.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`ScanChangesReceiver.Code.<メソッド名>`）と、
それが評価器と一致すること（`ScanChangesReceiver.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/ScanChangesReceiver.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.ScanChangesReceiver

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/scan_changes_receiver.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel ScanChangesReceiver.program =
      { stdout := "[\"an\"]\n\"BANANA\"\nRuntimeError: string modified\n\"banana!\"\n\"istanbul\"\n\"strasse\"\n\"İ\"\n\"a_b_c\"\n\"ab\"\n\"a[.]b\"\n\"a\\\\b\"\n3\n-3\n2.0\n(-1/1)\n5\ndivided by 0\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

end SpinelSem.Specs.ScanChangesReceiver
