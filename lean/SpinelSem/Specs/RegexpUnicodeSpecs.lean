import SpinelSem.SpecSupport
import SpinelSem.FromRuby.RegexpUnicodeSpecs

/-!
# tests/programs/regexp_unicode_specs.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`RegexpUnicodeSpecs.Code.<メソッド名>`）と、
それが評価器と一致すること（`RegexpUnicodeSpecs.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/RegexpUnicodeSpecs.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.RegexpUnicodeSpecs

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/regexp_unicode_specs.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel RegexpUnicodeSpecs.program =
      { stdout := "\"京都府\"\nnil\n\"*と*\"\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

end SpinelSem.Specs.RegexpUnicodeSpecs
