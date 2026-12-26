import SpinelSem.SpecSupport
import SpinelSem.FromRuby.MeterStatus
import SpinelSem.KernelRfl

/-!
# tests/programs/meter_status.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`MeterStatus.Code.<メソッド名>`）と、
それが評価器と一致すること（`MeterStatus.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/MeterStatus.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.MeterStatus

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/meter_status.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel MeterStatus.program =
      { stdout := ":over\n:ok\n:unknown\n:unknown\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### 上限が決まっていないメーターの状態

`reading <=> limit` は、limit が数でなければ nil になるので、`status` は `:unknown` を返す。

- `no_limit`・`text_limit`・`symbol_limit`: どんな Float の reading でも、limit が nil・String・Symbol なら `:unknown`

前提: このファイルのトップレベルをメソッドの定義まで動かした状態（`ready`）から呼ぶ。呼び出しの深さとくり返しの上限は 9 以上。
-/

/-- メソッド表。 -/
abbrev methods : Methods := [MeterStatus.«status»]

/-- メソッドの定義まで動かした後の状態。それまでの出力は `out`。 -/
def ready (m : IntMode) (out : List String) : St :=
  (denoteTop 1 [] (MeterStatus.program.take 1) { mode := m, fuel := 1 } { env := [], out }).2

/-- `ready` は、トップレベルがメソッドの定義まで例外なく動いた状態で、そのときのメソッド表は `methods`。 -/
theorem ready_ok (m : IntMode) (k : Nat) (rest : Program) (n : Nat) (out : List String) :
    denoteTop (k + 1) [] (MeterStatus.program.take 1 ++ rest) { mode := m, fuel := n } { env := [], out } =
      denoteTop (k + 1) methods rest { mode := m, fuel := n } (ready m out) := by
  have h : (fun k rest n out => denoteTop (k + 1) [] (MeterStatus.program.take 1 ++ rest) { mode := .cruby, fuel := n } { env := [], out }) =
      fun k rest n out => denoteTop (k + 1) methods rest { mode := .cruby, fuel := n } (ready .cruby out) := by kernel_rfl
  have h' : (fun k rest n out => denoteTop (k + 1) [] (MeterStatus.program.take 1 ++ rest) { mode := .spinel, fuel := n } { env := [], out }) =
      fun k rest n out => denoteTop (k + 1) methods rest { mode := .spinel, fuel := n } (ready .spinel out) := by kernel_rfl
  cases m
  · exact congrFun (congrFun (congrFun (congrFun h k) rest) n) out
  · exact congrFun (congrFun (congrFun (congrFun h' k) rest) n) out

/-- メソッド `status` を呼び、例外なく返した値と、それまでの出力。 -/
def result (m : IntMode) (d n : Nat) (out : List String) (reading limit : Value) : Option (Value × List String) :=
  match table methods (d + 9) "status" [reading, limit] { mode := m, fuel := n + 9 } (ready m out) with
  | (.ok v, st) => some (v, st.out)
  | _ => none

/-- **上限が nil なら、どんな Float の値でも `:unknown`。** -/
theorem no_limit (m : IntMode) (d n : Nat) (out : List String) (x : Float.Model) :
    result m d n out (.float x) .nil = some (.sym "unknown", out) := by
  have h : (fun d n out x => result .cruby d n out (.float x) .nil) =
      fun _ _ out _ => some (.sym "unknown", out) := by kernel_rfl
  have h' : (fun d n out x => result .spinel d n out (.float x) .nil) =
      fun _ _ out _ => some (.sym "unknown", out) := by kernel_rfl
  cases m
  · exact congrFun (congrFun (congrFun (congrFun h d) n) out) x
  · exact congrFun (congrFun (congrFun (congrFun h' d) n) out) x

/-- **上限が String なら、どんな Float の値でも `:unknown`。** -/
theorem text_limit (m : IntMode) (d n : Nat) (out : List String) (x : Float.Model) (s : String) :
    result m d n out (.float x) (.str s) = some (.sym "unknown", out) := by
  have h : (fun d n out x s => result .cruby d n out (.float x) (.str s)) =
      fun _ _ out _ _ => some (.sym "unknown", out) := by kernel_rfl
  have h' : (fun d n out x s => result .spinel d n out (.float x) (.str s)) =
      fun _ _ out _ _ => some (.sym "unknown", out) := by kernel_rfl
  cases m
  · exact congrFun (congrFun (congrFun (congrFun (congrFun h d) n) out) x) s
  · exact congrFun (congrFun (congrFun (congrFun (congrFun h' d) n) out) x) s

/-- **上限が Symbol なら、どんな Float の値でも `:unknown`。** -/
theorem symbol_limit (m : IntMode) (d n : Nat) (out : List String) (x : Float.Model) (s : String) :
    result m d n out (.float x) (.sym s) = some (.sym "unknown", out) := by
  have h : (fun d n out x s => result .cruby d n out (.float x) (.sym s)) =
      fun _ _ out _ _ => some (.sym "unknown", out) := by kernel_rfl
  have h' : (fun d n out x s => result .spinel d n out (.float x) (.sym s)) =
      fun _ _ out _ _ => some (.sym "unknown", out) := by kernel_rfl
  cases m
  · exact congrFun (congrFun (congrFun (congrFun (congrFun h d) n) out) x) s
  · exact congrFun (congrFun (congrFun (congrFun (congrFun h' d) n) out) x) s

end SpinelSem.Specs.MeterStatus
