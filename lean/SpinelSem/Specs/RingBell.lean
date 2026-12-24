import SpinelSem.SpecSupport
import SpinelSem.FromRuby.RingBell
import SpinelSem.KernelRfl

/-!
# tests/programs/ring_bell.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`RingBell.Code.<メソッド名>`）と、
それが評価器と一致すること（`RingBell.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/RingBell.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.RingBell

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/ring_bell.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel RingBell.program =
      { stdout := "\"ding\"\n\"silence\"\n4\n7\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### 受け手が持たないメソッドを呼ぶメソッド

`Stone` は `ring` を持たない。読む前の書き換え（docs/decisions/2026-12-25-error-fields.md）は、呼ぶ前に受け手のクラスを調べて
NoMethodError を起こし、控えておいた受け手と引数を `e.receiver`・`e.args` の値にする。その形について、次が成り立つことを示す。

- `stone_or_other`: 受け手が `ring` を持たなければ、渡しておいた値が返る
- `bell_or_rings`: 持っていれば、`ring` の値が返る
- `stone_arg_kept`: `e.args` の要素は、呼び出しに渡した引数そのもの
- `stone_weight_kept`: `e.receiver` は、呼び出しの受け手そのもの

前提: このファイルのトップレベルをメソッドの定義まで動かした状態（`ready`）から呼ぶ。呼び出しの深さとくり返しの上限は 29 以上。
-/

/-- トップレベルの文のうち、メソッドの定義まで（控えておく場所 `$__sr_call` を作る文を含む）。 -/
abbrev defs : Program := RingBell.program.dropLast

/-- メソッド表。 -/
abbrev methods : Methods :=
  [RingBell.«stone_weight», RingBell.«stone_arg», RingBell.«stone_or», RingBell.«bell_or», RingBell.«refused_weight»,
    RingBell.«refused_args», RingBell.«ring_or»] ++ RingBell.«Stone».methodsIn [] ++ RingBell.«Bell».methodsIn [] ++
    [RingBell.«__sr_error_args», RingBell.«__sr_error_receiver», RingBell.«__sr_error_call», RingBell.«__sr_error_note»,
      RingBell.«__sr_lacks_1»]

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

/-- **受け手が `ring` を持たなければ、`stone_or(times, other)` は `other` を返す。** -/
theorem stone_or_other (m : IntMode) (d n : Nat) (out : List String) (times other : Value) :
    result m d n out "stone_or" [times, other] = some (other, out) := by
  have h : (fun d n out times other => result .cruby d n out "stone_or" [times, other]) =
      fun _ _ out _ other => some (other, out) := by kernel_rfl
  have h' : (fun d n out times other => result .spinel d n out "stone_or" [times, other]) =
      fun _ _ out _ other => some (other, out) := by kernel_rfl
  cases m
  · exact congrFun (congrFun (congrFun (congrFun (congrFun h d) n) out) times) other
  · exact congrFun (congrFun (congrFun (congrFun (congrFun h' d) n) out) times) other

/-- **受け手が `ring` を持っていれば、`bell_or(sound, other)` は `ring` の値 `sound` を返す。** -/
theorem bell_or_rings (m : IntMode) (d n : Nat) (out : List String) (sound other : Value) :
    result m d n out "bell_or" [sound, other] = some (sound, out) := by
  have h : (fun d n out sound other => result .cruby d n out "bell_or" [sound, other]) =
      fun _ _ out sound _ => some (sound, out) := by kernel_rfl
  have h' : (fun d n out sound other => result .spinel d n out "bell_or" [sound, other]) =
      fun _ _ out sound _ => some (sound, out) := by kernel_rfl
  cases m
  · exact congrFun (congrFun (congrFun (congrFun (congrFun h d) n) out) sound) other
  · exact congrFun (congrFun (congrFun (congrFun (congrFun h' d) n) out) sound) other

/-- **`e.args` の要素は、呼び出しに渡した引数そのもの。** -/
theorem stone_arg_kept (m : IntMode) (d n : Nat) (out : List String) (times : Value) :
    result m d n out "stone_arg" [times] = some (times, out) := by
  have h : (fun d n out times => result .cruby d n out "stone_arg" [times]) =
      fun _ _ out times => some (times, out) := by kernel_rfl
  have h' : (fun d n out times => result .spinel d n out "stone_arg" [times]) =
      fun _ _ out times => some (times, out) := by kernel_rfl
  cases m
  · exact congrFun (congrFun (congrFun (congrFun h d) n) out) times
  · exact congrFun (congrFun (congrFun (congrFun h' d) n) out) times

/-- **`e.receiver` は、呼び出しの受け手そのもの。受け手の `weight` は、作ったときに渡した値のまま。** -/
theorem stone_weight_kept (m : IntMode) (d n : Nat) (out : List String) (weight times : Value) :
    result m d n out "stone_weight" [weight, times] = some (weight, out) := by
  have h : (fun d n out weight times => result .cruby d n out "stone_weight" [weight, times]) =
      fun _ _ out weight _ => some (weight, out) := by kernel_rfl
  have h' : (fun d n out weight times => result .spinel d n out "stone_weight" [weight, times]) =
      fun _ _ out weight _ => some (weight, out) := by kernel_rfl
  cases m
  · exact congrFun (congrFun (congrFun (congrFun (congrFun h d) n) out) weight) times
  · exact congrFun (congrFun (congrFun (congrFun (congrFun h' d) n) out) weight) times

end SpinelSem.Specs.RingBell
