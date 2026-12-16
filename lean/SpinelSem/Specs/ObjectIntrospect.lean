import SpinelSem.SpecSupport
import SpinelSem.FromRuby.ObjectIntrospect

/-!
# tests/programs/object_introspect.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`ObjectIntrospect.Code.<メソッド名>`）と、
それが評価器と一致すること（`ObjectIntrospect.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/ObjectIntrospect.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.ObjectIntrospect

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/object_introspect.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel ObjectIntrospect.program =
      { stdout := "nil\n5\ntrue\ntrue\ntrue\nfalse\nfalse\n\"b:3\"\n\"b\"\n2\n3\n2\ntrue\n2\n3\n1\nfalse\n:none\n[2, 4]\n[\"x\", 2]\n[\"x\", 4]\nfalse\ntrue\n\"x\"\ntrue\nfalse\n8\n4\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

end SpinelSem.Specs.ObjectIntrospect
