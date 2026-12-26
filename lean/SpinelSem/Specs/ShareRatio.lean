import SpinelSem.SpecSupport
import SpinelSem.FromRuby.ShareRatio
import SpinelSem.KernelRfl

/-!
# tests/programs/share_ratio.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`ShareRatio.Code.<メソッド名>`）と、
それが評価器と一致すること（`ShareRatio.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/ShareRatio.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.ShareRatio

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/share_ratio.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel ShareRatio.program =
      { stdout := "3/4\n0/1\n1/2\n3/1\n0/1\n0/1\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### 割合にできない入力を 0 にするメソッド

`ratio(input)` は `Rational(input)` で、変換できない値の ArgumentError・TypeError を `rescue` が受けて 0 を返す。`Rational(input)` は、
書き換え（docs/decisions/2026-12-25-numeric-conversions.md）が置いた定義 `__sr_fill_rational` の呼び出しとして読む。

- `rational_same`: どんな Rational も、そのまま返る
- `sym_zero`・`nil_zero`: どんな Symbol も nil も 0 になる

前提: このファイルのトップレベルをメソッドの定義まで動かした状態（`ready`）から呼ぶ。呼び出しの深さとくり返しの上限は 9 以上。
-/

/-- メソッド表。 -/
abbrev methods : Methods :=
  [ShareRatio.«ratio», ShareRatio.«__sr_fill_invalid», ShareRatio.«__sr_fill_rational_text»,
    ShareRatio.«__sr_fill_unconverted», ShareRatio.«__sr_fill_rational_of», ShareRatio.«__sr_fill_rational_operand»,
    ShareRatio.«__sr_fill_rational»]

/-- メソッドの定義まで動かした後の状態。それまでの出力は `out`。 -/
def ready (m : IntMode) (out : List String) : St :=
  (denoteTop 1 [] (ShareRatio.program.take 7) { mode := m, fuel := 1 } { env := [], out }).2

/-- `ready` は、トップレベルがメソッドの定義まで例外なく動いた状態で、そのときのメソッド表は `methods`。 -/
theorem ready_ok (m : IntMode) (k : Nat) (rest : Program) (n : Nat) (out : List String) :
    denoteTop (k + 1) [] (ShareRatio.program.take 7 ++ rest) { mode := m, fuel := n } { env := [], out } =
      denoteTop (k + 1) methods rest { mode := m, fuel := n } (ready m out) := by
  have h : (fun k rest n out => denoteTop (k + 1) [] (ShareRatio.program.take 7 ++ rest) { mode := .cruby, fuel := n } { env := [], out }) =
      fun k rest n out => denoteTop (k + 1) methods rest { mode := .cruby, fuel := n } (ready .cruby out) := by kernel_rfl
  have h' : (fun k rest n out => denoteTop (k + 1) [] (ShareRatio.program.take 7 ++ rest) { mode := .spinel, fuel := n } { env := [], out }) =
      fun k rest n out => denoteTop (k + 1) methods rest { mode := .spinel, fuel := n } (ready .spinel out) := by kernel_rfl
  cases m
  · exact congrFun (congrFun (congrFun (congrFun h k) rest) n) out
  · exact congrFun (congrFun (congrFun (congrFun h' k) rest) n) out

/-- メソッド `ratio` を呼び、例外なく返した値と、それまでの出力。 -/
def result (m : IntMode) (d n : Nat) (out : List String) (input : Value) : Option (Value × List String) :=
  match table methods (d + 9) "ratio" [input] { mode := m, fuel := n + 9 } (ready m out) with
  | (.ok v, st) => some (v, st.out)
  | _ => none

/-- Rational の値 `p/q`。 -/
def rational (p q : Int) : Value := .obj "Rational" [("@d", .int q), ("@n", .int p)]

/-- **どんな Rational も、そのまま返る。** -/
theorem rational_same (m : IntMode) (d n : Nat) (out : List String) (p q : Int) :
    result m d n out (rational p q) = some (rational p q, out) := by
  have h : (fun d n out p q => result .cruby d n out (rational p q)) = fun _ _ out p q => some (rational p q, out) := by kernel_rfl
  have h' : (fun d n out p q => result .spinel d n out (rational p q)) = fun _ _ out p q => some (rational p q, out) := by kernel_rfl
  cases m
  · exact congrFun (congrFun (congrFun (congrFun (congrFun h d) n) out) p) q
  · exact congrFun (congrFun (congrFun (congrFun (congrFun h' d) n) out) p) q

/-- **どんな Symbol も 0 になる。** TypeError が起き、`rescue` の節が受ける。 -/
theorem sym_zero (m : IntMode) (d n : Nat) (out : List String) (x : String) :
    result m d n out (.sym x) = some (rational 0 1, out) := by
  have h : (fun d n out x => result .cruby d n out (.sym x)) = fun _ _ out _ => some (rational 0 1, out) := by kernel_rfl
  have h' : (fun d n out x => result .spinel d n out (.sym x)) = fun _ _ out _ => some (rational 0 1, out) := by kernel_rfl
  cases m
  · exact congrFun (congrFun (congrFun (congrFun h d) n) out) x
  · exact congrFun (congrFun (congrFun (congrFun h' d) n) out) x

/-- **nil も 0 になる。** -/
theorem nil_zero (m : IntMode) (d n : Nat) (out : List String) :
    result m d n out .nil = some (rational 0 1, out) := by
  have h : (fun d n out => result .cruby d n out .nil) = fun _ _ out => some (rational 0 1, out) := by kernel_rfl
  have h' : (fun d n out => result .spinel d n out .nil) = fun _ _ out => some (rational 0 1, out) := by kernel_rfl
  cases m
  · exact congrFun (congrFun (congrFun h d) n) out
  · exact congrFun (congrFun (congrFun h' d) n) out

end SpinelSem.Specs.ShareRatio
