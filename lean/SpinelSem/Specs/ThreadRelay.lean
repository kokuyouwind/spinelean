import SpinelSem.SpecSupport
import SpinelSem.FromRuby.ThreadRelay
import SpinelSem.KernelRfl

/-!
# tests/programs/thread_relay.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`ThreadRelay.Code.<メソッド名>`）と、
それが評価器と一致すること（`ThreadRelay.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/ThreadRelay.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.ThreadRelay

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/thread_relay.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel ThreadRelay.program =
      { stdout := "[1, 2, :done]\n[\"a\", 2.5, :done]\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### Queue でつないだ3つの計算

`relay(a, b)` は、`a`・`b` を1本目の `Queue` に積み、中継のスレッドが2本目の `Queue` に積み直し、使う側のスレッドが取り出して配列に書く。
読む前の書き換え（docs/decisions/2026-12-24-thread-queue.md）が、取り出す側のスレッドを必要になるまで動かさない1本のプログラムに直した、
その形について示す。

- `relay_run`: どんな Integer `a`・`b` でも、値は `[a, b, :done]` になる。つまり、値は積んだ順に、1つも抜けずに届く
- `relay_quiet`: 出力はしない

示しているのは、書き換えた後の1本のプログラムの性質。元のファイルがどの順に切り替わっても同じ結果になることは Lean では示していない
（docs/trust-boundary.md の「信頼する基盤」）。

前提: このファイルのトップレベルを `relay` の定義まで動かした状態（`ready`）から呼ぶ。呼び出しの深さとくり返しの上限は 20 以上。
-/

/-- メソッド表。 -/
abbrev methods : Methods :=
  [ThreadRelay.«relay», ThreadRelay.«__sr_take», ThreadRelay.«__sr_still»] ++
    ThreadRelay.«Thread».methodsIn []

/-- `relay` の定義まで動かした後の状態。それまでの出力は `out`。 -/
def ready (m : IntMode) (out : List String) : St :=
  (denoteTop 6 [] (ThreadRelay.program.take 11) { mode := m, fuel := 6 } { env := [], out }).2

/-- `ready` は、トップレベルが `relay` の定義まで例外なく動いた状態で、そのときのメソッド表は `methods`。 -/
theorem ready_ok (m : IntMode) (k : Nat) (rest : Program) (n : Nat) (out : List String) :
    denoteTop (k + 6) [] (ThreadRelay.program.take 11 ++ rest) { mode := m, fuel := n + 6 } { env := [], out } =
      denoteTop (k + 6) methods rest { mode := m, fuel := n + 6 } (ready m out) := by
  have h : (fun k rest n out => denoteTop (k + 6) [] (ThreadRelay.program.take 11 ++ rest) { mode := .cruby, fuel := n + 6 } { env := [], out }) =
      fun k rest n out => denoteTop (k + 6) methods rest { mode := .cruby, fuel := n + 6 } (ready .cruby out) := by kernel_rfl
  have h' : (fun k rest n out => denoteTop (k + 6) [] (ThreadRelay.program.take 11 ++ rest) { mode := .spinel, fuel := n + 6 } { env := [], out }) =
      fun k rest n out => denoteTop (k + 6) methods rest { mode := .spinel, fuel := n + 6 } (ready .spinel out) := by kernel_rfl
  cases m
  · exact congrFun (congrFun (congrFun (congrFun h k) rest) n) out
  · exact congrFun (congrFun (congrFun (congrFun h' k) rest) n) out

/-- `relay(a, b)` を呼んだ結果。 -/
def run (m : IntMode) (d n : Nat) (out : List String) (a b : Int) : Outcome Value :=
  table methods (d + 20) "relay" [.int a, .int b] { mode := m, fuel := n + 20 } (ready m out)

/-- 返した配列の中身。 -/
def elements : Outcome Value → Option (List Value)
  | (.ok (.ref "Array" i), st) => arrGet st.heap i
  | _ => none

/-- **値は積んだ順に、抜けずに届く。** -/
theorem relay_run (m : IntMode) (d n : Nat) (out : List String) (a b : Int) :
    elements (run m d n out a b) = some [.int a, .int b, .sym "done"] := by
  have h : (fun d n out a b => elements (run .cruby d n out a b)) =
      fun _ _ _ a b => some [.int a, .int b, .sym "done"] := by kernel_rfl
  have h' : (fun d n out a b => elements (run .spinel d n out a b)) =
      fun _ _ _ a b => some [.int a, .int b, .sym "done"] := by kernel_rfl
  cases m
  · exact congrFun (congrFun (congrFun (congrFun (congrFun h d) n) out) a) b
  · exact congrFun (congrFun (congrFun (congrFun (congrFun h' d) n) out) a) b

/-- **`relay` は出力しない。** -/
theorem relay_quiet (m : IntMode) (d n : Nat) (out : List String) (a b : Int) : (run m d n out a b).2.out = out := by
  have h : (fun d n out a b => (run .cruby d n out a b).2.out) = fun _ _ out _ _ => out := by kernel_rfl
  have h' : (fun d n out a b => (run .spinel d n out a b).2.out) = fun _ _ out _ _ => out := by kernel_rfl
  cases m
  · exact congrFun (congrFun (congrFun (congrFun (congrFun h d) n) out) a) b
  · exact congrFun (congrFun (congrFun (congrFun (congrFun h' d) n) out) a) b

end SpinelSem.Specs.ThreadRelay
