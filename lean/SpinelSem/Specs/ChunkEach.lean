import SpinelSem.SpecSupport
import SpinelSem.FromRuby.ChunkEach

/-!
# tests/programs/chunk_each.rb の定理

`bin/balas add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`ChunkEach.Code.<メソッド名>`）と、
それが評価器と一致すること（`ChunkEach.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/ChunkEach.lean` にある。
書き方は docs/balas-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/balas specs` が Ruby のファイルと一致するか確かめ、`bin/balas specs --update` が作り直す。
-/

namespace SpinelSem.Specs.ChunkEach

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/chunk_each.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel ChunkEach.program =
      { stdout := "[[1, 2], [2, 1], [3, 3], [1, 1]]\n[]\n3\n3\n1-2\n4-5\n7\n[2, 2, 1]\n[1, 7, 17]\n[[0, [1, 2]], [1, [3, 4, 5]], [2, [6]]]\n[\"a:2\", \"b:1\", \"c:2\"]\n3\n[[0, false, 1], [1, true, 2]]\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

end SpinelSem.Specs.ChunkEach
