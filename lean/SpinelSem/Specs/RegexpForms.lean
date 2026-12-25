import SpinelSem.SpecSupport
import SpinelSem.FromRuby.RegexpForms

/-!
# tests/programs/regexp_forms.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`RegexpForms.Code.<メソッド名>`）と、
それが評価器と一致すること（`RegexpForms.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/RegexpForms.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.RegexpForms

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/regexp_forms.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel RegexpForms.program =
      { stdout := "\"1_234_567\"\n\"12\"\n\"b of \\\"a\\\"\"\n\"a of \\\"a\\\"\"\n\"none\"\n[\"info\", \"[info] \", \"[] ready\"]\n[nil, nil, \"ready\"]\n[\"y\", \"1\"]\n[nil, \"1\"]\n[\"aXb3\", \"12\", \"X\"]\n[\"regexp not matched\", nil]\n\"pattern a+\"\n\"match aa\"\n\"other\"\n2\n\"b\"\n2\n\"b\"\noffset 2 does not land on character boundary\nwrong argument type Integer (expected MatchData)\n0\n0\n/(?i-mx:a)|b\\.c/\n/a/i\n/(?!)/\nnil\nno implicit conversion of Symbol into String\nbad pattern\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

end SpinelSem.Specs.RegexpForms
