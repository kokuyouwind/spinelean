import SpinelSem.SpecSupport
import SpinelSem.FromRuby.DraftVersion
import SpinelSem.KernelRfl

/-!
# tests/programs/draft_version.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`DraftVersion.Code.<メソッド名>`）と、
それが評価器と一致すること（`DraftVersion.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/DraftVersion.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.DraftVersion

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/draft_version.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel DraftVersion.program =
      { stdout := "\"plan\"\nnil\ntrue\ntrue\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### 自分で決めた clone

読む前の書き換え（docs/decisions/2026-12-25-own-protocols.md）は、`freeze:` を受け取る自作の `clone` を、受け手のクラスで呼び先を選ぶ関数に直す。
その形について、題と注記がどんな値でも次が成り立つことを示す。

- `title_kept`: 写しは、もとの下書きの題を引き継ぐ
- `note_dropped`: 写しの注記は nil になる
- `freeze_not_inherited`: 凍結した下書きを `clone` しても、写しは凍結していない（組み込みの `clone` は凍結を引き継ぐ）
- `freeze_on_request`: `freeze: true` を渡すと、写しは凍結している

前提: このファイルのトップレベルをメソッドの定義まで動かした状態（`ready`）から呼ぶ。呼び出しの深さとくり返しの上限は 19 以上。
-/

/-- トップレベルの文のうち、メソッドの定義まで。終わりの文は、`initialize` を飛ばす印 `$__sr_bare` の初めの値（nil）で、
読んだ AST では最初に動く式（ここでは1つ目の `p` の文）の頭にある。 -/
abbrev defs : Program := DraftVersion.program.dropLast.dropLast ++ [.expr (.constSet "$__sr_bare" (.arr [.nil]))]

/-- メソッド表。 -/
abbrev methods : Methods :=
  [DraftVersion.«sealed?», DraftVersion.«reopened?», DraftVersion.«cloned_note», DraftVersion.«cloned_title»] ++
    DraftVersion.«Draft».methodsIn [] ++ [DraftVersion.«__sr_clone_of», DraftVersion.«__sr_clone»]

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

/-- **写しは、もとの下書きの題を引き継ぐ。** -/
theorem title_kept (m : IntMode) (d n : Nat) (out : List String) (title note : Value) :
    result m d n out "cloned_title" [title, note] = some (title, out) := by
  have h : (fun d n out title note => result .cruby d n out "cloned_title" [title, note]) = fun _ _ out title _ => some (title, out) := by kernel_rfl
  have h' : (fun d n out title note => result .spinel d n out "cloned_title" [title, note]) = fun _ _ out title _ => some (title, out) := by kernel_rfl
  cases m
  · exact congrFun (congrFun (congrFun (congrFun (congrFun h d) n) out) title) note
  · exact congrFun (congrFun (congrFun (congrFun (congrFun h' d) n) out) title) note

/-- **写しの注記は nil になる。** -/
theorem note_dropped (m : IntMode) (d n : Nat) (out : List String) (title note : Value) :
    result m d n out "cloned_note" [title, note] = some (.nil, out) := by
  have h : (fun d n out title note => result .cruby d n out "cloned_note" [title, note]) = fun _ _ out _ _ => some (.nil, out) := by kernel_rfl
  have h' : (fun d n out title note => result .spinel d n out "cloned_note" [title, note]) = fun _ _ out _ _ => some (.nil, out) := by kernel_rfl
  cases m
  · exact congrFun (congrFun (congrFun (congrFun (congrFun h d) n) out) title) note
  · exact congrFun (congrFun (congrFun (congrFun (congrFun h' d) n) out) title) note

/-- **凍結した下書きを `clone` しても、写しは凍結していない。** -/
theorem freeze_not_inherited (m : IntMode) (d n : Nat) (out : List String) (title note : Value) :
    result m d n out "reopened?" [title, note] = some (.bool true, out) := by
  have h : (fun d n out title note => result .cruby d n out "reopened?" [title, note]) = fun _ _ out _ _ => some (.bool true, out) := by kernel_rfl
  have h' : (fun d n out title note => result .spinel d n out "reopened?" [title, note]) = fun _ _ out _ _ => some (.bool true, out) := by kernel_rfl
  cases m
  · exact congrFun (congrFun (congrFun (congrFun (congrFun h d) n) out) title) note
  · exact congrFun (congrFun (congrFun (congrFun (congrFun h' d) n) out) title) note

/-- **`freeze: true` を渡すと、写しは凍結している。** -/
theorem freeze_on_request (m : IntMode) (d n : Nat) (out : List String) (title note : Value) :
    result m d n out "sealed?" [title, note] = some (.bool true, out) := by
  have h : (fun d n out title note => result .cruby d n out "sealed?" [title, note]) = fun _ _ out _ _ => some (.bool true, out) := by kernel_rfl
  have h' : (fun d n out title note => result .spinel d n out "sealed?" [title, note]) = fun _ _ out _ _ => some (.bool true, out) := by kernel_rfl
  cases m
  · exact congrFun (congrFun (congrFun (congrFun (congrFun h d) n) out) title) note
  · exact congrFun (congrFun (congrFun (congrFun (congrFun h' d) n) out) title) note

end SpinelSem.Specs.DraftVersion
