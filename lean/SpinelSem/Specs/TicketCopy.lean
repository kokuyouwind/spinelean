import SpinelSem.SpecSupport
import SpinelSem.FromRuby.TicketCopy
import SpinelSem.KernelRfl

/-!
# tests/programs/ticket_copy.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`TicketCopy.Code.<メソッド名>`）と、
それが評価器と一致すること（`TicketCopy.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/TicketCopy.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.TicketCopy

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/ticket_copy.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel TicketCopy.program =
      { stdout := "30\n12\n1\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### 写しを書き換えるメソッド

読む前の書き換え（docs/decisions/2026-12-24-object-copies.md）は、`ticket.dup` を、`initialize` を動かさずに新しいオブジェクトを作り、
インスタンス変数を写してから `initialize_copy` の本体を動かす関数に直す。その形について、どんな席でも次が成り立つことを示す。

- `old_seat_kept`: 写しの席を変えても、もとの切符の席は変わらない
- `new_seat_set`: 写しの席は、変えた後の値になる
- `copies_counted`: `initialize_copy` が1回だけ動き、写しの `copies` は 1 になる

前提: このファイルのトップレベルをメソッドの定義まで動かした状態（`ready`）から呼ぶ。呼び出しの深さとくり返しの上限は 19 以上。
-/

/-- トップレベルの文のうち、メソッドの定義まで。終わりの文は、`initialize` を飛ばす印 `$__sr_bare` の初めの値（nil）で、
読んだ AST では最初に動く式（ここでは `p` の文）の頭にある。 -/
abbrev defs : Program := TicketCopy.program.dropLast ++ [.expr (.constSet "$__sr_bare" (.arr [.nil]))]

/-- メソッド表。 -/
abbrev methods : Methods := 
  [TicketCopy.«copies_of», TicketCopy.«old_seat», TicketCopy.«new_seat», TicketCopy.«moved»] ++ TicketCopy.«Ticket».methodsIn [] ++
    [TicketCopy.«__sr_dup_of»]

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

/-- **写しの席を変えても、もとの切符の席は `old_seat(from, to)` の from のまま。** -/
theorem old_seat_kept (m : IntMode) (d n : Nat) (out : List String) (src to : Value) :
    result m d n out "old_seat" [src, to] = some (src, out) := by
  have h : (fun d n out src to => result .cruby d n out "old_seat" [src, to]) = fun _ _ out src _ => some (src, out) := by kernel_rfl
  have h' : (fun d n out src to => result .spinel d n out "old_seat" [src, to]) = fun _ _ out src _ => some (src, out) := by kernel_rfl
  cases m
  · exact congrFun (congrFun (congrFun (congrFun (congrFun h d) n) out) src) to
  · exact congrFun (congrFun (congrFun (congrFun (congrFun h' d) n) out) src) to

/-- **写しの席は、変えた後の値 `to` になる。** -/
theorem new_seat_set (m : IntMode) (d n : Nat) (out : List String) (src to : Value) :
    result m d n out "new_seat" [src, to] = some (to, out) := by
  have h : (fun d n out src to => result .cruby d n out "new_seat" [src, to]) = fun _ _ out _ to => some (to, out) := by kernel_rfl
  have h' : (fun d n out src to => result .spinel d n out "new_seat" [src, to]) = fun _ _ out _ to => some (to, out) := by kernel_rfl
  cases m
  · exact congrFun (congrFun (congrFun (congrFun (congrFun h d) n) out) src) to
  · exact congrFun (congrFun (congrFun (congrFun (congrFun h' d) n) out) src) to

/-- **写すときに `initialize_copy` が1回だけ動き、`copies` は 1 になる。** `initialize` は動かないので 0 には戻らない。 -/
theorem copies_counted (m : IntMode) (d n : Nat) (out : List String) (seat to : Value) :
    result m d n out "copies_of" [seat, to] = some (.int 1, out) := by
  have h : (fun d n out seat to => result .cruby d n out "copies_of" [seat, to]) = fun _ _ out _ _ => some (.int 1, out) := by kernel_rfl
  have h' : (fun d n out seat to => result .spinel d n out "copies_of" [seat, to]) = fun _ _ out _ _ => some (.int 1, out) := by kernel_rfl
  cases m
  · exact congrFun (congrFun (congrFun (congrFun (congrFun h d) n) out) seat) to
  · exact congrFun (congrFun (congrFun (congrFun (congrFun h' d) n) out) seat) to

end SpinelSem.Specs.TicketCopy
