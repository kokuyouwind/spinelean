import SpinelSem.SpecSupport
import SpinelSem.FromRuby.VoteTally

/-!
# tests/programs/vote_tally.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`VoteTally.Code.<メソッド名>`）と、
それが評価器と一致すること（`VoteTally.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/VoteTally.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.VoteTally

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/vote_tally.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel VoteTally.program =
      { stdout := "{\"ruby\" => 3, \"lean\" => 2, \"tla\" => 1}\n[[\"ruby\", 3], [\"lean\", 2], [\"tla\", 1]]\n[\"ruby\", 3]\n{4 => [\"ruby\", \"lean\", \"ruby\", \"ruby\", \"lean\"], 3 => [\"tla\"]}\n[\"ruby\", \"lean\", \"tla\"]\n3\ntrue\n0\n[[1, 3, 5], [2, 4, 6]]\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

end SpinelSem.Specs.VoteTally
