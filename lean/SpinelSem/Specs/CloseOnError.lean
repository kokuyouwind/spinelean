import SpinelSem.SpecSupport
import SpinelSem.FromRuby.CloseOnError
import SpinelSem.KernelRfl

/-!
# tests/programs/close_on_error.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`CloseOnError.Code.<メソッド名>`）と、
それが評価器と一致すること（`CloseOnError.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/CloseOnError.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.CloseOnError

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/close_on_error.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel CloseOnError.program =
      { stdout := "[true, \"start\\ndone\\n\"]\n[true, \"start\\n\"]\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### 途中で例外になっても閉じられるファイル

`write_log(path, fails)` は、`File.open` のブロックの中で `"start\n"` を書き、`fails` が真なら例外を起こし、偽なら `"done\n"` も書く。
例外は外で受け取り、`[log.closed?, File.read(path)]` を返す。

- `write_log_run`: `fails` がどちらでも、ファイルは閉じられている。中身は、例外の前に書いた分が必ず残り、後に書くはずだった分は、
  例外が起きなかったときだけ入る
- `write_log_quiet`: 出力はしない

`File` は、読む前の書き換え（docs/decisions/2026-12-25-program-files.md）が入れた代わりのクラスで、中身をプログラムの中に持つ。
書き込みが失敗しないことと、ほかのプログラムが同じファイルを触らないことは、定理の外に置いた前提（docs/trust-boundary/changes/2026-12-25-program-files.md）。

前提: トップレベルを `write_log` の定義まで動かした状態（`ready`）から、`"app.log"` という名前で呼ぶ。呼び出しの深さとくり返しの上限は 30 以上。
-/

/-- トップレベルの `write_log` の定義まで（読む前の書き換えが入れたクラスを含む）。 -/
def defs : Program := CloseOnError.program.take 14

/-- `defs` を動かした後のメソッド表。 -/
def methods : Methods :=
  defs.foldl (fun ms t => match t with
    | .classDef c => c.methodsIn ms ++ ms
    | .defn d => d :: ms
    | .expr _ => ms) []

/-- `defs` を動かした後の状態。それまでの出力は `out`。 -/
def ready (m : IntMode) (out : List String) : St :=
  (denoteTop 1 [] defs { mode := m, fuel := 1 } { env := [], out }).2

/-- `ready` は、トップレベルが `write_log` の定義まで例外なく動いた状態で、そのときのメソッド表は `methods`。 -/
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

/-- `write_log("app.log", fails)` を呼んだ結果。 -/
def run (m : IntMode) (d n : Nat) (out : List String) (fails : Bool) : Outcome Value :=
  table methods (d + 30) "write_log" [.str "app.log", .bool fails] { mode := m, fuel := n + 30 } (ready m out)

/-- 返した `[閉じられているか, ファイルの中身]`。 -/
def closedAndText : Outcome Value → Option (Bool × String)
  | (.ok (.ref "Array" i), st) =>
    match arrGet st.heap i with
    | some [.bool closed, .str s] => some (closed, s)
    | some [.bool closed, .ref "String" j] => (strGet st.heap j).map (closed, ·)
    | _ => none
  | _ => none

/-- 結果と、呼んだ後の出力を一緒に計算したもの。 -/
theorem write_log_both (m : IntMode) (d n : Nat) (out : List String) (fails : Bool) :
    (closedAndText (run m d n out fails), (run m d n out fails).2.out) =
      (some (true, if fails then "start\n" else "start\ndone\n"), out) := by
  have h (m : IntMode) (fails : Bool) : (fun d n out => (fun r => (closedAndText r, r.2.out)) (run m d n out fails)) =
      fun _ _ out => (some (true, if fails then "start\n" else "start\ndone\n"), out) := by
    cases m <;> cases fails <;> kernel_rfl
  exact congrFun (congrFun (congrFun (h m fails) d) n) out

/-- **例外が起きても起きなくても、ファイルは閉じられ、それまでに書いた分がちょうど残る。** -/
theorem write_log_run (m : IntMode) (d n : Nat) (out : List String) (fails : Bool) :
    closedAndText (run m d n out fails) = some (true, if fails then "start\n" else "start\ndone\n") :=
  congrArg Prod.fst (write_log_both m d n out fails)

/-- **`write_log` は出力しない。** -/
theorem write_log_quiet (m : IntMode) (d n : Nat) (out : List String) (fails : Bool) : (run m d n out fails).2.out = out :=
  congrArg Prod.snd (write_log_both m d n out fails)

end SpinelSem.Specs.CloseOnError
