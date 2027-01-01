import SpinelSem.SpecSupport
import SpinelSem.FromRuby.SharedLabels

/-!
# tests/programs/shared_labels.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`SharedLabels.Code.<メソッド名>`）と、
それが評価器と一致すること（`SharedLabels.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/SharedLabels.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.SharedLabels

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/shared_labels.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel SharedLabels.program =
      { stdout := "\"ab!\"\n\"ab-cd?\"\ntrue\n\"ab-cd?\"\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/


/-!
2つの名前で持つ String は、ヒープの1つの番地を指す。前提 `h` は、番地 `a` に、中身が `s` の書き換えできる String があること。

- `append_shared`: `b << t` は番地 `a` の中身を変えるので、同じ番地を持つほかの名前からも `s ++ t` が見える
- `message_of_shared`: 例外に渡すと、文は渡したときの中身になる。String の中身は変わらず、後の書き換えは対象外で止まる
-/

/-- **`b << t` の後は、番地 `a` の String の中身が `s ++ t`**。返すのは同じ番地。 -/
theorem append_shared (call : Callee) (a : Nat) (s t : String) (c : Ctx) (st : St) (h : st.heap[a]? = some (.strBuf s)) :
    dispatch call (.ref "String" a) "<<" [.str t] c st = (.ok (.ref "String" a), st.setHeap a (.strBuf (s ++ t))) := by
  have hg : strGet st.heap a = some s := by simp [strGet, h]
  simp [dispatch, dispatchO, strRefSendO, isBuiltinMethod, builtinMethodNames, hg, strOwnNames, strOwnO, strPiece,
    strDeref, strSetO, St.setHeap, Value.isStrRef, strUnlock, h]

/-- **例外に渡した String の文は、渡したときの中身 `s`**。 -/
theorem message_of_shared (call : Callee) (a : Nat) (s : String) (c : Ctx) (st : St) (h : st.heap[a]? = some (.strBuf s)) :
    dispatch call .nil "%conv" [.str "%msg", .ref "String" a] c st =
      (.ok (.str s), st.setHeap a (.frozen (.frozen (.byteStr .utf8 (strBytes s)) true) true)) := by
  have hd : dispatch call .nil "%conv" [.str "%msg", .ref "String" a] c st = excTextO (.ref "String" a) st := by
    with_unfolding_all rfl
  rw [hd, excTextO, h]

end SpinelSem.Specs.SharedLabels
