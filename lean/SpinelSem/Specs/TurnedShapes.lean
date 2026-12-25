import SpinelSem.SpecSupport
import SpinelSem.FromRuby.TurnedShapes
import SpinelSem.KernelRfl

/-!
# tests/programs/turned_shapes.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`TurnedShapes.Code.<メソッド名>`）と、
それが評価器と一致すること（`TurnedShapes.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/TurnedShapes.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.TurnedShapes

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/turned_shapes.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel TurnedShapes.program =
      { stdout := "4\n4\n8\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### クラスの値から作った図形を回す

`turned_width(shape, width, height)` は、`shape[width, height]` で作った図形の縦と横を入れ替えたものを、もう一度 `shape[...]` で作り、
その横を返す。`shape` はクラスの値で、呼び先のクラスは実行のときに決まる（`classCallO`）。

- `rect_turned`・`tile_turned`: `Rect`（Struct）でも `Tile`（Data）でも、どんな値を渡しても、もとの縦になる

前提: このファイルのトップレベルをメソッドの定義まで動かした状態（`ready`）から呼ぶ。呼び出しの深さとくり返しの上限は 9 以上。
-/

/-- メソッド表。 -/
abbrev methods : Methods :=
  let rect := TurnedShapes.«Rect».methodsIn []
  let shapes := TurnedShapes.«Tile».methodsIn rect ++ rect
  TurnedShapes.«turned_width» :: shapes

/-- メソッドの定義まで動かした後の状態。それまでの出力は `out`。 -/
def ready (m : IntMode) (out : List String) : St :=
  (denoteTop 1 [] (TurnedShapes.program.take 3) { mode := m, fuel := 1 } { env := [], out }).2

/-- `ready` は、トップレベルがメソッドの定義まで例外なく動いた状態で、そのときのメソッド表は `methods`。 -/
theorem ready_ok (m : IntMode) (k : Nat) (rest : Program) (n : Nat) (out : List String) :
    denoteTop (k + 1) [] (TurnedShapes.program.take 3 ++ rest) { mode := m, fuel := n } { env := [], out } =
      denoteTop (k + 1) methods rest { mode := m, fuel := n } (ready m out) := by
  have h : (fun k rest n out => denoteTop (k + 1) [] (TurnedShapes.program.take 3 ++ rest) { mode := .cruby, fuel := n } { env := [], out }) =
      fun k rest n out => denoteTop (k + 1) methods rest { mode := .cruby, fuel := n } (ready .cruby out) := by kernel_rfl
  have h' : (fun k rest n out => denoteTop (k + 1) [] (TurnedShapes.program.take 3 ++ rest) { mode := .spinel, fuel := n } { env := [], out }) =
      fun k rest n out => denoteTop (k + 1) methods rest { mode := .spinel, fuel := n } (ready .spinel out) := by kernel_rfl
  cases m
  · exact congrFun (congrFun (congrFun (congrFun h k) rest) n) out
  · exact congrFun (congrFun (congrFun (congrFun h' k) rest) n) out

/-- メソッド `turned_width` を呼び、例外なく返した値と、それまでの出力。 -/
def result (m : IntMode) (d n : Nat) (out : List String) (shape width height : Value) : Option (Value × List String) :=
  match table methods (d + 9) "turned_width" [shape, width, height] { mode := m, fuel := n + 9 } (ready m out) with
  | (.ok v, st) => some (v, st.out)
  | _ => none

/-- **`Rect` を回した横は、どんな値でも、もとの縦になる。** -/
theorem rect_turned (m : IntMode) (d n : Nat) (out : List String) (w : Value) (z : Value) :
    result m d n out (classVal "Rect") w z = some (z, out) := by
  have h : (fun d n out w z => result .cruby d n out (classVal "Rect") w z) =
      fun _ _ out _ z => some (z, out) := by kernel_rfl
  have h' : (fun d n out w z => result .spinel d n out (classVal "Rect") w z) =
      fun _ _ out _ z => some (z, out) := by kernel_rfl
  cases m
  · exact congrFun (congrFun (congrFun (congrFun (congrFun h d) n) out) w) z
  · exact congrFun (congrFun (congrFun (congrFun (congrFun h' d) n) out) w) z

/-- **`Tile` を回した横は、どんな値でも、もとの縦になる。** -/
theorem tile_turned (m : IntMode) (d n : Nat) (out : List String) (w : Value) (z : Value) :
    result m d n out (classVal "Tile") w z = some (z, out) := by
  have h : (fun d n out w z => result .cruby d n out (classVal "Tile") w z) =
      fun _ _ out _ z => some (z, out) := by kernel_rfl
  have h' : (fun d n out w z => result .spinel d n out (classVal "Tile") w z) =
      fun _ _ out _ z => some (z, out) := by kernel_rfl
  cases m
  · exact congrFun (congrFun (congrFun (congrFun (congrFun h d) n) out) w) z
  · exact congrFun (congrFun (congrFun (congrFun (congrFun h' d) n) out) w) z

end SpinelSem.Specs.TurnedShapes
