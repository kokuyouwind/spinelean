import SpinelSem.SpecSupport
import SpinelSem.FromRuby.HashEnumMethods

/-!
# tests/programs/hash_enum_methods.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`HashEnumMethods.Code.<メソッド名>`）と、
それが評価器と一致すること（`HashEnumMethods.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/HashEnumMethods.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.HashEnumMethods

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/hash_enum_methods.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel HashEnumMethods.program =
      { stdout := "[[:bob, 5], [:carol, 4]]\ntrue\n[:bob]\n[[:alice, 3], [:carol, 4]]\n[:carol, 4]\n[:alice, 3]\n13\n12\n{alice: 6, bob: 10, carol: 8}\n{\"alice\" => 3, \"bob\" => 5, \"carol\" => 4}\n{alice: 4, bob: 6, carol: 5}\n{2 => :a, 3 => :b, 4 => :c}\nalice bob carol \n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

end SpinelSem.Specs.HashEnumMethods
