import SpinelSem.SpecSupport
import SpinelSem.FromRuby.FiberInterleave
import SpinelSem.KernelRfl

/-!
# tests/programs/fiber_interleave.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`FiberInterleave.Code.<メソッド名>`）と、
それが評価器と一致すること（`FiberInterleave.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/FiberInterleave.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.FiberInterleave

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/fiber_interleave.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel FiberInterleave.program =
      { stdout := "[1, 2, true, 3, :done, false]\n[\"a\", nil, true, 2.5, :done, false]\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### 値を渡し合いながら交互に進む2つの計算

`interleave(a, b, c)` は、`Fiber` の中と外で同じ配列 `log` に書きながら、`resume` と `Fiber.yield` で値を渡し合う。
読む前の書き換え（docs/decisions/2026-12-24-fiber.md）が `Fiber` を続きの場所を覚える Proc に直した、その形について示す。

- `interleave_run`: どんな Integer `a`・`b`・`c` でも、`log` は `[a, b, true, c, :done, false]` になる。つまり、本体は
  1度目の `resume(a)` で `a` を受け取って `Fiber.yield(b)` まで進み、`b` を返して止まる。2度目の `resume(c)` で
  `Fiber.yield` の値が `c` になって続きから進み、最後の値 `:done` を返して終わる
- `interleave_quiet`: 出力はしない

前提: このファイルのトップレベルを `interleave` の定義まで動かした状態（`ready`）から呼ぶ。呼び出しの深さとくり返しの上限は 9 以上。
-/

/-- メソッド表。 -/
abbrev methods : Methods :=
  [FiberInterleave.«interleave», FiberInterleave.«__sr_fiber_stop», FiberInterleave.«__sr_fiber_list», FiberInterleave.«__sr_fiber_integer»] ++
    FiberInterleave.«Fiber».methodsIn [] ++ FiberInterleave.«FiberError».methodsIn []

/-- `interleave` の定義まで動かした後の状態。それまでの出力は `out`。 -/
def ready (m : IntMode) (out : List String) : St :=
  (denoteTop 1 [] (FiberInterleave.program.take 7) { mode := m, fuel := 1 } { env := [], out }).2

/-- `ready` は、トップレベルが `interleave` の定義まで例外なく動いた状態で、そのときのメソッド表は `methods`。 -/
theorem ready_ok (m : IntMode) (k : Nat) (rest : Program) (n : Nat) (out : List String) :
    denoteTop (k + 1) [] (FiberInterleave.program.take 7 ++ rest) { mode := m, fuel := n } { env := [], out } =
      denoteTop (k + 1) methods rest { mode := m, fuel := n } (ready m out) := by
  have h : (fun k rest n out => denoteTop (k + 1) [] (FiberInterleave.program.take 7 ++ rest) { mode := .cruby, fuel := n } { env := [], out }) =
      fun k rest n out => denoteTop (k + 1) methods rest { mode := .cruby, fuel := n } (ready .cruby out) := by kernel_rfl
  have h' : (fun k rest n out => denoteTop (k + 1) [] (FiberInterleave.program.take 7 ++ rest) { mode := .spinel, fuel := n } { env := [], out }) =
      fun k rest n out => denoteTop (k + 1) methods rest { mode := .spinel, fuel := n } (ready .spinel out) := by kernel_rfl
  cases m
  · exact congrFun (congrFun (congrFun (congrFun h k) rest) n) out
  · exact congrFun (congrFun (congrFun (congrFun h' k) rest) n) out

/-- `interleave(a, b, c)` を呼んだ結果。 -/
def run (m : IntMode) (d n : Nat) (out : List String) (a b c : Int) : Outcome Value :=
  table methods (d + 9) "interleave" [.int a, .int b, .int c] { mode := m, fuel := n + 9 } (ready m out)

/-- 返した配列の中身。 -/
def elements : Outcome Value → Option (List Value)
  | (.ok (.ref "Array" i), st) => arrGet st.heap i
  | _ => none

/-- **`resume` と `Fiber.yield` は値を渡し合い、本体は止まったところから進む。** -/
theorem interleave_run (m : IntMode) (d n : Nat) (out : List String) (a b c : Int) :
    elements (run m d n out a b c) = some [.int a, .int b, .bool true, .int c, .sym "done", .bool false] := by
  have h : (fun d n out a b c => elements (run .cruby d n out a b c)) =
      fun _ _ _ a b c => some [.int a, .int b, .bool true, .int c, .sym "done", .bool false] := by kernel_rfl
  have h' : (fun d n out a b c => elements (run .spinel d n out a b c)) =
      fun _ _ _ a b c => some [.int a, .int b, .bool true, .int c, .sym "done", .bool false] := by kernel_rfl
  cases m
  · exact congrFun (congrFun (congrFun (congrFun (congrFun (congrFun h d) n) out) a) b) c
  · exact congrFun (congrFun (congrFun (congrFun (congrFun (congrFun h' d) n) out) a) b) c

/-- **`interleave` は出力しない。** -/
theorem interleave_quiet (m : IntMode) (d n : Nat) (out : List String) (a b c : Int) : (run m d n out a b c).2.out = out := by
  have h : (fun d n out a b c => (run .cruby d n out a b c).2.out) = fun _ _ out _ _ _ => out := by kernel_rfl
  have h' : (fun d n out a b c => (run .spinel d n out a b c).2.out) = fun _ _ out _ _ _ => out := by kernel_rfl
  cases m
  · exact congrFun (congrFun (congrFun (congrFun (congrFun (congrFun h d) n) out) a) b) c
  · exact congrFun (congrFun (congrFun (congrFun (congrFun (congrFun h' d) n) out) a) b) c

end SpinelSem.Specs.FiberInterleave
