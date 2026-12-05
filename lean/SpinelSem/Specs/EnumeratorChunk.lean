import SpinelSem.SpecSupport
import SpinelSem.FromRuby.EnumeratorChunk

/-!
# tests/programs/enumerator_chunk.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`EnumeratorChunk.Code.<メソッド名>`）と、
それが評価器と一致すること（`EnumeratorChunk.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/EnumeratorChunk.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.EnumeratorChunk

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/enumerator_chunk.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel EnumeratorChunk.program =
      { stdout := "[\"0:apple\", \"1:avocado\", \"2:banana\", \"3:blueberry\", \"4:cherry\"]\n[5, 14, 18, 36, 30]\n[[\"a\", [\"apple\", \"avocado\"]], [\"b\", [\"banana\", \"blueberry\"]], [\"c\", [\"cherry\"]]]\n[\"apple+avocado\", \"banana+blueberry\", \"cherry\"]\n[\"apple\", \"banana\", \"cherry\"]\n64\n95.5\n[-0.5, 1.5, 2, 3]\n[2, 3, 1]\n[1, 2, 1, 1, 3]\n[0, 1, 4, 9]\n[[3, 0], [4, 1], [5, 2]]\n[\"a\", \"bb\", \"ccc\"]\n0 x=1\n1 y=2\n[[1, 2, 3], [4, 5, 6], [7]]\n[1, 2, 3]\n[[0, [0]], [true, [1, 3]], [0, [0]], [false, [2, 4]]]\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

end SpinelSem.Specs.EnumeratorChunk
