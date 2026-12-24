import SpinelSem.SpecSupport
import SpinelSem.FromRuby.ThreadGather
import SpinelSem.KernelRfl

/-!
# tests/programs/thread_gather.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`ThreadGather.Code.<メソッド名>`）と、
それが評価器と一致すること（`ThreadGather.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/ThreadGather.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.ThreadGather

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/thread_gather.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel ThreadGather.program =
      { stdout := "[:started, \"late\", 2, 1]\n[:started, \"late\", nil, \"a\"]\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### スレッドの値を集める

`gather(a, b)` は、`a`・`b` を受け取るスレッドと、失敗するスレッドを作り、作った順と違う順に待つ。読む前の書き換え
（docs/decisions/2026-12-24-thread.md）が、作ったところで本体を動かす1本のプログラムに直した、その形について示す。

- `gather_run`: どんな Integer `a`・`b` でも、値は `[:started, "late", b, a]` になる。つまり、スレッドの値は、渡した引数のまま。
  スレッドの例外は、作ったところではなく（`:started` は必ず入る）、`value` で待ったところに届く
- `gather_quiet`: 出力はしない

示しているのは、書き換えた後の1本のプログラムの性質。元のファイルがどの順に切り替わっても同じ結果になることは Lean では示していない。
書き換えの条件（harness/source_rewrite_threads.rb）と、切り替わりを差し込む検査（harness/thread_check.rb）で支える
（docs/trust-boundary.md の「信頼する基盤」）。

前提: このファイルのトップレベルを `gather` の定義まで動かした状態（`ready`）から呼ぶ。呼び出しの深さとくり返しの上限は 9 以上。
-/

/-- メソッド表。 -/
abbrev methods : Methods :=
  [ThreadGather.«gather», ThreadGather.«__sr_thread_aset», ThreadGather.«__sr_thread_aref», ThreadGather.«__sr_still»] ++
    ThreadGather.«Thread».methodsIn []

/-- `gather` の定義まで動かした後の状態。それまでの出力は `out`。 -/
def ready (m : IntMode) (out : List String) : St :=
  (denoteTop 4 [] (ThreadGather.program.take 11) { mode := m, fuel := 4 } { env := [], out }).2

/-- `ready` は、トップレベルが `gather` の定義まで例外なく動いた状態で、そのときのメソッド表は `methods`。 -/
theorem ready_ok (m : IntMode) (k : Nat) (rest : Program) (n : Nat) (out : List String) :
    denoteTop (k + 4) [] (ThreadGather.program.take 11 ++ rest) { mode := m, fuel := n + 4 } { env := [], out } =
      denoteTop (k + 4) methods rest { mode := m, fuel := n + 4 } (ready m out) := by
  have h : (fun k rest n out => denoteTop (k + 4) [] (ThreadGather.program.take 11 ++ rest) { mode := .cruby, fuel := n + 4 } { env := [], out }) =
      fun k rest n out => denoteTop (k + 4) methods rest { mode := .cruby, fuel := n + 4 } (ready .cruby out) := by kernel_rfl
  have h' : (fun k rest n out => denoteTop (k + 4) [] (ThreadGather.program.take 11 ++ rest) { mode := .spinel, fuel := n + 4 } { env := [], out }) =
      fun k rest n out => denoteTop (k + 4) methods rest { mode := .spinel, fuel := n + 4 } (ready .spinel out) := by kernel_rfl
  cases m
  · exact congrFun (congrFun (congrFun (congrFun h k) rest) n) out
  · exact congrFun (congrFun (congrFun (congrFun h' k) rest) n) out

/-- `gather(a, b)` を呼んだ結果。 -/
def run (m : IntMode) (d n : Nat) (out : List String) (a b : Int) : Outcome Value :=
  table methods (d + 9) "gather" [.int a, .int b] { mode := m, fuel := n + 9 } (ready m out)

/-- 返した配列の中身。 -/
def elements : Outcome Value → Option (List Value)
  | (.ok (.ref "Array" i), st) => arrGet st.heap i
  | _ => none

/-- **スレッドの値は渡した引数のまま、例外は `value` で届く。** -/
theorem gather_run (m : IntMode) (d n : Nat) (out : List String) (a b : Int) :
    elements (run m d n out a b) = some [.sym "started", .str "late", .int b, .int a] := by
  have h : (fun d n out a b => elements (run .cruby d n out a b)) =
      fun _ _ _ a b => some [.sym "started", .str "late", .int b, .int a] := by kernel_rfl
  have h' : (fun d n out a b => elements (run .spinel d n out a b)) =
      fun _ _ _ a b => some [.sym "started", .str "late", .int b, .int a] := by kernel_rfl
  cases m
  · exact congrFun (congrFun (congrFun (congrFun (congrFun h d) n) out) a) b
  · exact congrFun (congrFun (congrFun (congrFun (congrFun h' d) n) out) a) b

/-- **`gather` は出力しない。** -/
theorem gather_quiet (m : IntMode) (d n : Nat) (out : List String) (a b : Int) : (run m d n out a b).2.out = out := by
  have h : (fun d n out a b => (run .cruby d n out a b).2.out) = fun _ _ out _ _ => out := by kernel_rfl
  have h' : (fun d n out a b => (run .spinel d n out a b).2.out) = fun _ _ out _ _ => out := by kernel_rfl
  cases m
  · exact congrFun (congrFun (congrFun (congrFun (congrFun h d) n) out) a) b
  · exact congrFun (congrFun (congrFun (congrFun (congrFun h' d) n) out) a) b

end SpinelSem.Specs.ThreadGather
