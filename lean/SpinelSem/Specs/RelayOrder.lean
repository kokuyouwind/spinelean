import SpinelSem.SpecSupport
import SpinelSem.FromRuby.RelayOrder
import SpinelSem.KernelRfl

/-!
# tests/programs/relay_order.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`RelayOrder.Code.<メソッド名>`）と、
それが評価器と一致すること（`RelayOrder.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/RelayOrder.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.RelayOrder

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/relay_order.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel RelayOrder.program =
      { stdout := "[\"ann\", \"bob\", \"cid\", \"dan\", \"eve\"]\n[1, 2, 3]\n#<Enumerator: [\"ann\", \"bob\", \"cid\", \"dan\", \"eve\"]:select>\n[\"ann\", \"cid\", \"eve\"]\n[\"eve\", \"dan\", \"cid\", \"bob\", \"ann\"]\n{0 => [\"ann\", \"cid\"], 1 => [\"bob\"]}\n[[\"ann\", \"bob\"], [\"cid\"]]\nnil\nnil\n[[\"ann\", 0], [\"bob\", 1], [\"cid\", 2]]\n\"dan\"\n\"eve\"\n\"iteration reached an end\"\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
`running_order(first, second)` は、`first.chain(second)`（Enumerator::Chain）を最後まで回して、`first` の後に `second` を並べた新しい配列を
返す。2人と1人のチームについて、名前がどんな文字列でも成り立つことを示す（`running_order_joins`）。もとの2つの配列は変わらない。

前提: 呼び出しの深さとくり返しの上限は 19 以上。
-/

/-- 配列を2つ持つヒープから `running_order` を呼び、返した配列の中身と、もとの2つの配列の中身。 -/
def result (m : IntMode) (d n : Nat) (out : List String) (xs ys : List Value) :
    Option (Option (List Value) × Option (List Value) × Option (List Value) × List String) :=
  match table [RelayOrder.«running_order»] (d + 19) "running_order" [.ref "Array" 0, .ref "Array" 1] { mode := m, fuel := n + 19 }
      { env := [], out, heap := [.arr xs, .arr ys] } with
  | (.ok (.ref "Array" a), st) => some (arrGet st.heap a, arrGet st.heap 0, arrGet st.heap 1, st.out)
  | _ => none

/-- **`chain` でつないだ順は、1つ目の配列の後に2つ目の配列。** -/
theorem running_order_joins (m : IntMode) (d n : Nat) (out : List String) (x y z : String) :
    result m d n out [.str x, .str y] [.str z] =
      some (some [.str x, .str y, .str z], some [.str x, .str y], some [.str z], out) := by
  have h : (fun d n out x y z => result .cruby d n out [.str x, .str y] [.str z]) =
      fun _ _ out x y z => some (some [.str x, .str y, .str z], some [.str x, .str y], some [.str z], out) := by kernel_rfl
  have h' : (fun d n out x y z => result .spinel d n out [.str x, .str y] [.str z]) =
      fun _ _ out x y z => some (some [.str x, .str y, .str z], some [.str x, .str y], some [.str z], out) := by kernel_rfl
  cases m
  · exact congrFun (congrFun (congrFun (congrFun (congrFun (congrFun h d) n) out) x) y) z
  · exact congrFun (congrFun (congrFun (congrFun (congrFun (congrFun h' d) n) out) x) y) z

end SpinelSem.Specs.RelayOrder
