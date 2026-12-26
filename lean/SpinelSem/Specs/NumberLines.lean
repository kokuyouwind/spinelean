import SpinelSem.SpecSupport
import SpinelSem.FromRuby.NumberLines
import SpinelSem.KernelRfl

/-!
# tests/programs/number_lines.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`NumberLines.Code.<メソッド名>`）と、
それが評価器と一致すること（`NumberLines.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/NumberLines.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.NumberLines

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/number_lines.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel NumberLines.program =
      { stdout := "11:   a + b\n  a + b\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### あとで回す `map!`

読む前の書き換え（docs/decisions/2026-12-25-stored-enumerators.md）は、変数に入れたブロックなしの `lines.map!` を、受け手とメソッドの名前を
覚えたオブジェクトに直す。2行の文面がどんな文字列でも、次が成り立つことを示す。

- `second_line_numbered`: 回した後の2行目は、番号 11 と元の行をつないだ文字列になる
- `before_numbering_kept`: 回すまで、2行目は元のまま

前提: このファイルのトップレベルをメソッドの定義まで動かした状態（`ready`）から呼ぶ。呼び出しの深さとくり返しの上限は 19 以上。
-/

/-- トップレベルの文のうち、メソッドの定義まで。 -/
abbrev defs : Program := NumberLines.program.dropLast.dropLast

/-- メソッド表。 -/
abbrev methods : Methods :=
  [NumberLines.«before_numbering», NumberLines.«second_line»] ++ NumberLines.«Stored__sr_v».methodsIn [] ++ [NumberLines.«__sr_stored_map_bang»]

/-- メソッドの定義まで動かした後の状態。それまでの出力は `out`。 -/
def ready (m : IntMode) (out : List String) : St :=
  (denoteTop 1 [] defs { mode := m, fuel := 1 } { env := [], out }).2

/-- `ready` は、トップレベルがメソッドの定義まで例外なく動いた状態で、そのときのメソッド表は `methods`。 -/
theorem ready_ok (m : IntMode) (k : Nat) (rest : Program) (n : Nat) (out : List String) :
    denoteTop (k + 1) [] (defs ++ rest) { mode := m, fuel := n } { env := [], out } =
      denoteTop (k + 1) methods rest { mode := m, fuel := n } (ready m out) := by
  have h : (fun k rest n out => denoteTop (k + 1) [] (defs ++ rest) { mode := .cruby, fuel := n } { env := [], out }) =
      fun k rest n out => denoteTop (k + 1) methods rest { mode := .cruby, fuel := n } (ready .cruby out) := by kernel_rfl
  have h' : (fun k rest n out => denoteTop (k + 1) [] (defs ++ rest) { mode := .spinel, fuel := n } { env := [], out }) =
      fun k rest n out => denoteTop (k + 1) methods rest { mode := .spinel, fuel := n } (ready .spinel out) := by kernel_rfl
  cases m
  · exact congrFun (congrFun (congrFun (congrFun h k) rest) n) out
  · exact congrFun (congrFun (congrFun (congrFun h' k) rest) n) out

/-- メソッド f を呼び、例外なく返した値と、それまでの出力。 -/
def result (m : IntMode) (d n : Nat) (out : List String) (f : String) (args : List Value) : Option (Value × List String) :=
  match table methods (d + 19) f args { mode := m, fuel := n + 19 } (ready m out) with
  | (.ok v, st) => some (v, st.out)
  | _ => none

/-- **回した後の2行目は、番号と元の行をつないだ文字列になる。** -/
theorem second_line_numbered (m : IntMode) (d n : Nat) (out : List String) (head body : String) :
    result m d n out "second_line" [.str head, .str body] = some (.str ("11: " ++ body), out) := by
  have h : (fun d n out head body => result .cruby d n out "second_line" [.str head, .str body]) =
      fun _ _ out _ body => some (.str ("11: " ++ body), out) := by kernel_rfl
  have h' : (fun d n out head body => result .spinel d n out "second_line" [.str head, .str body]) =
      fun _ _ out _ body => some (.str ("11: " ++ body), out) := by kernel_rfl
  cases m
  · exact congrFun (congrFun (congrFun (congrFun (congrFun h d) n) out) head) body
  · exact congrFun (congrFun (congrFun (congrFun (congrFun h' d) n) out) head) body

/-- **回すまで、2行目は元のまま。** -/
theorem before_numbering_kept (m : IntMode) (d n : Nat) (out : List String) (head body : String) :
    result m d n out "before_numbering" [.str head, .str body] = some (.str body, out) := by
  have h : (fun d n out head body => result .cruby d n out "before_numbering" [.str head, .str body]) =
      fun _ _ out _ body => some (.str body, out) := by kernel_rfl
  have h' : (fun d n out head body => result .spinel d n out "before_numbering" [.str head, .str body]) =
      fun _ _ out _ body => some (.str body, out) := by kernel_rfl
  cases m
  · exact congrFun (congrFun (congrFun (congrFun (congrFun h d) n) out) head) body
  · exact congrFun (congrFun (congrFun (congrFun (congrFun h' d) n) out) head) body

end SpinelSem.Specs.NumberLines
