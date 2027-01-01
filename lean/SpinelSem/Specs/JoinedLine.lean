import SpinelSem.SpecSupport
import SpinelSem.FromRuby.JoinedLine

/-!
# tests/programs/joined_line.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`JoinedLine.Code.<メソッド名>`）と、
それが評価器と一致すること（`JoinedLine.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/JoinedLine.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.JoinedLine

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/joined_line.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel JoinedLine.program =
      { stdout := "1-2\nno implicit conversion of Integer into String\nno implicit conversion of Array into String\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
String でない区切りの `join`（`rb_ary_join`）。前提 `h` は、番地 `a` に配列 `xs` があること。

- `join_wrong_separator`: 空でなければ、CRuby モードでも Spinel モードでも同じ TypeError
- `join_empty_any_separator`: 空の配列では、CRuby は区切りを見ずに空の String を返す
-/

/-- 区切りが整数の `join` は、どのモードでも `joinSepE` が決める。 -/
theorem dispatch_join (call : Callee) (a : Nat) (xs : List Value) (n : Int) (c : Ctx) (st : St)
    (h : st.heap[a]? = some (.arr xs)) :
    dispatch call (.ref "Array" a) "join" [.int n] c st = liftE st (joinSepE c.mode st.heap a xs (.int n)) := by
  have hg : arrGet st.heap a = some xs := by simp [arrGet, h]
  have he : enumFallback "Array" "join" false = false := by decide
  simp [dispatch, dispatchO, he, arraySendO, hg]
  with_unfolding_all rfl

/-- **空でない配列の `join(n)` は TypeError**（CRuby モードと Spinel モードで同じ）。 -/
theorem join_wrong_separator (call : Callee) (a : Nat) (v : Value) (vs : List Value) (n : Int) (c : Ctx) (st : St)
    (h : st.heap[a]? = some (.arr (v :: vs))) :
    dispatch call (.ref "Array" a) "join" [.int n] c st =
      (.error (.exc "TypeError" "no implicit conversion of Integer into String"), st) := by
  rw [dispatch_join call a _ n c st h]; rfl

/-- **空の配列の `join(n)` は、CRuby モードでは空の String**。 -/
theorem join_empty_any_separator (call : Callee) (a : Nat) (n : Int) (c : Ctx) (st : St) (hm : c.mode = .cruby)
    (h : st.heap[a]? = some (.arr [])) :
    dispatch call (.ref "Array" a) "join" [.int n] c st = (.ok (.str ""), st) := by
  rw [dispatch_join call a _ n c st h, hm]; rfl

end SpinelSem.Specs.JoinedLine
