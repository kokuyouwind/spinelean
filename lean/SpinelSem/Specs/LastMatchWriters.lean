import SpinelSem.SpecSupport
import SpinelSem.FromRuby.LastMatchWriters

/-!
# tests/programs/last_match_writers.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`LastMatchWriters.Code.<メソッド名>`）と、
それが評価器と一致すること（`LastMatchWriters.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/LastMatchWriters.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.LastMatchWriters

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/last_match_writers.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel LastMatchWriters.program =
      { stdout := "[\"=10\", \"10\"]\n[nil, nil]\n[\"w\", \"e\"]\n[8, \"e\"]\n[3, \"e\"]\n[[:size, \"12\"], \"12px\"]\n[[:size, \"3\"], \"3em\"]\n[[:color, \"f\"], \"#f\"]\n[[:color, nil], nil]\n[:none, nil]\n[nil, nil]\n[\"ab\", \"-c\", \"-d\"]\n\"c\"\n[\"ab-c\", \"-d\", \"\"]\n\"d\"\nfalse\nnil\ntrue\n\"b\"\n3\n\"ab-\"\n\"b-\"\n\"-\"\n\"ac-d\"\n\"a1b-2c-d\"\n\"c\"\nnil\nnil\n\"c\"\n\"c\"\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

end SpinelSem.Specs.LastMatchWriters
