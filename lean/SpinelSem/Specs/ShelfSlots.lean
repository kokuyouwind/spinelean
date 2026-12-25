import SpinelSem.SpecSupport
import SpinelSem.FromRuby.ShelfSlots
import SpinelSem.KernelRfl

/-!
# tests/programs/shelf_slots.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`ShelfSlots.Code.<メソッド名>`）と、
それが評価器と一致すること（`ShelfSlots.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/ShelfSlots.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.ShelfSlots

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/shelf_slots.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel ShelfSlots.program =
      { stdout := "\"green\"\n\"gold\"\n3\nno implicit conversion of Pebble into Integer\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### 引数の変換

`xs[Slot.new(1)]` は `Slot` の `to_int` を、`h.merge(Sticker.new(color))` は `Sticker` の `to_hash` を呼んでから、組み込みのメソッドを動かす。
読む前の書き換え（docs/decisions/2026-12-25-argument-conversions.md）は、呼び出しの前に引数を変換する。その形について、次が成り立つことを示す。

- `middle_center`: 添字は `to_int` の値になる
- `color_from_sticker`・`size_kept`: `merge` は `to_hash` の値を足し、ほかのキーは変えない
- `refusal_message`: 変換を持たない値は TypeError になる

前提: このファイルのトップレベルをメソッドの定義まで動かした状態（`ready`）から呼ぶ。呼び出しの深さとくり返しの上限は 29 以上。
-/

/-- トップレベルの文のうち、メソッドの定義まで。 -/
abbrev defs : Program := ShelfSlots.program.dropLast.dropLast

/-- メソッド表。 -/
abbrev methods : Methods :=
  [ShelfSlots.«refusal», ShelfSlots.«size_of», ShelfSlots.«color_of», ShelfSlots.«stickered», ShelfSlots.«middle»] ++
    ShelfSlots.«Pebble».methodsIn [] ++ ShelfSlots.«Sticker».methodsIn [] ++ ShelfSlots.«Slot».methodsIn [] ++
    [ShelfSlots.«__sr_cv_need_to_hash», ShelfSlots.«__sr_cv_need_to_int», ShelfSlots.«__sr_cv_merge_1_0», ShelfSlots.«__sr_cv_copy»,
      ShelfSlots.«__sr_cv_op1_1_0», ShelfSlots.«__sr_cv_none_in», ShelfSlots.«__sr_cv_none», ShelfSlots.«__sr_cv_user», ShelfSlots.«__sr_cv_own»]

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
  match table methods (d + 29) f args { mode := m, fuel := n + 29 } (ready m out) with
  | (.ok v, st) => some (v, st.out)
  | _ => none

/-- **`middle(l, c, r)` は c を返す。** `[l, c, r][Slot.new(1)]` は、`Slot` の `to_int` の値 1 の要素を読む。 -/
theorem middle_center (m : IntMode) (d n : Nat) (out : List String) (left center right : Value) :
    result m d n out "middle" [left, center, right] = some (center, out) := by
  have h : (fun d n out left center right => result .cruby d n out "middle" [left, center, right]) =
      fun _ _ out _ center _ => some (center, out) := by kernel_rfl
  have h' : (fun d n out left center right => result .spinel d n out "middle" [left, center, right]) =
      fun _ _ out _ center _ => some (center, out) := by kernel_rfl
  cases m
  · exact congrFun (congrFun (congrFun (congrFun (congrFun (congrFun h d) n) out) left) center) right
  · exact congrFun (congrFun (congrFun (congrFun (congrFun (congrFun h' d) n) out) left) center) right

/-- **`merge` に渡した `Sticker` の `to_hash` の値が、前の `:color` を置き換える。** -/
theorem color_from_sticker (m : IntMode) (d n : Nat) (out : List String) (size color : Value) :
    result m d n out "color_of" [size, color] = some (color, out) := by
  have h : (fun d n out size color => result .cruby d n out "color_of" [size, color]) =
      fun _ _ out _ color => some (color, out) := by kernel_rfl
  have h' : (fun d n out size color => result .spinel d n out "color_of" [size, color]) =
      fun _ _ out _ color => some (color, out) := by kernel_rfl
  cases m
  · exact congrFun (congrFun (congrFun (congrFun (congrFun h d) n) out) size) color
  · exact congrFun (congrFun (congrFun (congrFun (congrFun h' d) n) out) size) color

/-- **`to_hash` の値にないキーは、`merge` の前の値のまま。** -/
theorem size_kept (m : IntMode) (d n : Nat) (out : List String) (size color : Value) :
    result m d n out "size_of" [size, color] = some (size, out) := by
  have h : (fun d n out size color => result .cruby d n out "size_of" [size, color]) =
      fun _ _ out size _ => some (size, out) := by kernel_rfl
  have h' : (fun d n out size color => result .spinel d n out "size_of" [size, color]) =
      fun _ _ out size _ => some (size, out) := by kernel_rfl
  cases m
  · exact congrFun (congrFun (congrFun (congrFun (congrFun h d) n) out) size) color
  · exact congrFun (congrFun (congrFun (congrFun (congrFun h' d) n) out) size) color

/-- **`to_int` を持たない `Pebble` を添字にすると、配列の中身によらず、決まったメッセージの TypeError になる。** -/
theorem refusal_message (m : IntMode) (d n : Nat) (out : List String) (item : Value) :
    result m d n out "refusal" [item] = some (.str "no implicit conversion of Pebble into Integer", out) := by
  have h : (fun d n out item => result .cruby d n out "refusal" [item]) =
      fun _ _ out _ => some (.str "no implicit conversion of Pebble into Integer", out) := by kernel_rfl
  have h' : (fun d n out item => result .spinel d n out "refusal" [item]) =
      fun _ _ out _ => some (.str "no implicit conversion of Pebble into Integer", out) := by kernel_rfl
  cases m
  · exact congrFun (congrFun (congrFun (congrFun h d) n) out) item
  · exact congrFun (congrFun (congrFun (congrFun h' d) n) out) item

end SpinelSem.Specs.ShelfSlots
