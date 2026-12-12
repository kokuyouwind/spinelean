import SpinelSem.SpecSupport
import SpinelSem.FromRuby.HashOneParamBlock

/-!
# tests/programs/hash_one_param_block.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`HashOneParamBlock.Code.<メソッド名>`）と、
それが評価器と一致すること（`HashOneParamBlock.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/HashOneParamBlock.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.HashOneParamBlock

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/hash_one_param_block.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel HashOneParamBlock.program =
      { stdout := "[:a, 1]\n[:b, 2]\n[:c, 3]\n1\n2\n3\n{a: 1, b: 2, c: 3}\n[:a, :b, :c]\n[2, 2, 2]\n2\n{b: 2}\n{a: 1, c: 3}\n{b: 2, c: 3}\n{a: 1, b: 2, c: 3}\n[:b, 2]\n[0, [:b, 2], [:c, 3]]\n{1 => 10, 3 => 30}\n{1 => 10, 3 => 30}\n{3 => 30}\nnil\n{}\n{}\n[]\n0\n5\n6\n[5, 6]\n5\n3\n[:x, 1, nil]\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

end SpinelSem.Specs.HashOneParamBlock
