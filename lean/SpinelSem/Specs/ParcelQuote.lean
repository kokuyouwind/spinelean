import SpinelSem.SpecSupport
import SpinelSem.FromRuby.ParcelQuote
import SpinelSem.KernelRfl

/-!
# tests/programs/parcel_quote.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`ParcelQuote.Code.<メソッド名>`）と、
それが評価器と一致すること（`ParcelQuote.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/ParcelQuote.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.ParcelQuote

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/parcel_quote.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel ParcelQuote.program =
      { stdout := "[5, 120]\n[\"no weight\"]\n[40, 100]\n[nil, 100]\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### 例外を出す既定値

`fee` の `rate` の既定値は、重さがわからない（nil）と例外を出す。意味論の既定値の式は `raise` を読まないので、読む前の書き換え
（docs/decisions/2026-12-27-argument-forms.md）が、引数を `*args` で受けて本体のはじめに既定値を入れる形に直した。
その形について、どんな Integer でも次が成り立つことを示す。

- `quote_known`: 重さがわかれば、省いた `rate` は 120 になる
- `quote_unknown`: 重さが nil なら、既定値の途中の例外を `quote` が受け取り、その文面を返す
- `fee_given`・`fee_given_unknown`: `rate` を渡せば既定値は計算されず、重さが nil でも例外にならない

前提: このファイルのトップレベルを `quote` の定義まで動かした状態（`ready`）から呼ぶ。呼び出しの深さとくり返しの上限は 9 以上。
-/

/-- メソッド表。 -/
abbrev methods : Methods :=
  [ParcelQuote.«quote», ParcelQuote.«fee», ParcelQuote.«__sr_missing», ParcelQuote.«__sr_arity», ParcelQuote.«__sr_positional», ParcelQuote.«__sr_keywords»] ++
    ParcelQuote.«Keywords__sr_box».methodsIn []

/-- `quote` の定義まで動かした後の状態。それまでの出力は `out`。 -/
def ready (m : IntMode) (out : List String) : St :=
  (denoteTop 1 [] (ParcelQuote.program.take 7) { mode := m, fuel := 1 } { env := [], out }).2

/-- `ready` は、トップレベルが `quote` の定義まで例外なく動いた状態で、そのときのメソッド表は `methods`。 -/
theorem ready_ok (m : IntMode) (k : Nat) (rest : Program) (n : Nat) (out : List String) :
    denoteTop (k + 1) [] (ParcelQuote.program.take 7 ++ rest) { mode := m, fuel := n } { env := [], out } =
      denoteTop (k + 1) methods rest { mode := m, fuel := n } (ready m out) := by
  have h : (fun k rest n out => denoteTop (k + 1) [] (ParcelQuote.program.take 7 ++ rest) { mode := .cruby, fuel := n } { env := [], out }) =
      fun k rest n out => denoteTop (k + 1) methods rest { mode := .cruby, fuel := n } (ready .cruby out) := by kernel_rfl
  have h' : (fun k rest n out => denoteTop (k + 1) [] (ParcelQuote.program.take 7 ++ rest) { mode := .spinel, fuel := n } { env := [], out }) =
      fun k rest n out => denoteTop (k + 1) methods rest { mode := .spinel, fuel := n } (ready .spinel out) := by kernel_rfl
  cases m
  · exact congrFun (congrFun (congrFun (congrFun h k) rest) n) out
  · exact congrFun (congrFun (congrFun (congrFun h' k) rest) n) out

/-- メソッド f を呼んだ結果。 -/
def run (m : IntMode) (d n : Nat) (out : List String) (f : String) (args : List Value) : Outcome Value :=
  table methods (d + 9) f args { mode := m, fuel := n + 9 } (ready m out)

/-- 結果: 返した配列の中身か、例外のクラスとメッセージ。 -/
def answer : Outcome Value → Option (Except (String × String) (List Value))
  | (.ok (.ref "Array" i), st) => (arrGet st.heap i).map .ok
  | (.error (.exc c msg _), _) => some (.error (c, msg))
  | _ => none

/-- **`quote(kg)` は、省いた `rate` を 120 にして `[kg, 120]` を返す。** -/
theorem quote_known (m : IntMode) (d n : Nat) (out : List String) (w : Int) :
    answer (run m d n out "quote" [.int w]) = some (.ok [.int w, .int 120]) := by
  have h : (fun d n out w => answer (run .cruby d n out "quote" [.int w])) =
      fun _ _ _ w => some (.ok [.int w, .int 120]) := by kernel_rfl
  have h' : (fun d n out w => answer (run .spinel d n out "quote" [.int w])) =
      fun _ _ _ w => some (.ok [.int w, .int 120]) := by kernel_rfl
  cases m
  · exact congrFun (congrFun (congrFun (congrFun h d) n) out) w
  · exact congrFun (congrFun (congrFun (congrFun h' d) n) out) w

/-- **`quote(nil)` は、既定値の途中の例外を受け取って `["no weight"]` を返す。** -/
theorem quote_unknown (m : IntMode) (d n : Nat) (out : List String) :
    answer (run m d n out "quote" [.nil]) = some (.ok [.str "no weight"]) := by
  have h : (fun d n out => answer (run .cruby d n out "quote" [.nil])) =
      fun _ _ _ => some (.ok [.str "no weight"]) := by kernel_rfl
  have h' : (fun d n out => answer (run .spinel d n out "quote" [.nil])) =
      fun _ _ _ => some (.ok [.str "no weight"]) := by kernel_rfl
  cases m
  · exact congrFun (congrFun (congrFun h d) n) out
  · exact congrFun (congrFun (congrFun h' d) n) out

/-- **`fee(kg, rate)` は `[kg, rate]` を返す。** -/
theorem fee_given (m : IntMode) (d n : Nat) (out : List String) (w : Int) (r : Int) :
    answer (run m d n out "fee" [.int w, .int r]) = some (.ok [.int w, .int r]) := by
  have h : (fun d n out w r => answer (run .cruby d n out "fee" [.int w, .int r])) =
      fun _ _ _ w r => some (.ok [.int w, .int r]) := by kernel_rfl
  have h' : (fun d n out w r => answer (run .spinel d n out "fee" [.int w, .int r])) =
      fun _ _ _ w r => some (.ok [.int w, .int r]) := by kernel_rfl
  cases m
  · exact congrFun (congrFun (congrFun (congrFun (congrFun h d) n) out) w) r
  · exact congrFun (congrFun (congrFun (congrFun (congrFun h' d) n) out) w) r

/-- **`rate` を渡せば、`kg` が nil でも既定値の例外は起きない。** -/
theorem fee_given_unknown (m : IntMode) (d n : Nat) (out : List String) (r : Int) :
    answer (run m d n out "fee" [.nil, .int r]) = some (.ok [.nil, .int r]) := by
  have h : (fun d n out r => answer (run .cruby d n out "fee" [.nil, .int r])) =
      fun _ _ _ r => some (.ok [.nil, .int r]) := by kernel_rfl
  have h' : (fun d n out r => answer (run .spinel d n out "fee" [.nil, .int r])) =
      fun _ _ _ r => some (.ok [.nil, .int r]) := by kernel_rfl
  cases m
  · exact congrFun (congrFun (congrFun (congrFun h d) n) out) r
  · exact congrFun (congrFun (congrFun (congrFun h' d) n) out) r

end SpinelSem.Specs.ParcelQuote
