import SpinelSem.SpecSupport
import SpinelSem.FromRuby.OptionalPrice
import SpinelSem.KernelRfl

/-!
# tests/programs/optional_price.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`OptionalPrice.Code.<メソッド名>`）と、
それが評価器と一致すること（`OptionalPrice.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/OptionalPrice.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.OptionalPrice

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/optional_price.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel OptionalPrice.program =
      { stdout := "120\n0\n0\n35\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### 値段のないものを NoMethodError で見分けるメソッド

`price` を持たない値に `item.price` を呼ぶと、意味論は `missingCall` で NoMethodError を起こし、`rescue` の節が 0 を返す。

- `book_price`: `Book` の値段は、作るときに渡した値になる
- `int_zero`・`str_zero`・`float_zero`・`bool_zero`・`nil_zero`: どんな Integer・String・Float・true と false・nil も 0 になる

前提: このファイルのトップレベルをメソッドの定義まで動かした状態（`ready`）から呼ぶ。呼び出しの深さとくり返しの上限は 9 以上。
-/

/-- メソッド表。 -/
abbrev methods : Methods := [OptionalPrice.«price_or_zero»] ++ OptionalPrice.«Book».methodsIn []

/-- メソッドの定義まで動かした後の状態。それまでの出力は `out`。 -/
def ready (m : IntMode) (out : List String) : St :=
  (denoteTop 1 [] (OptionalPrice.program.take 2) { mode := m, fuel := 1 } { env := [], out }).2

/-- `ready` は、トップレベルがメソッドの定義まで例外なく動いた状態で、そのときのメソッド表は `methods`。 -/
theorem ready_ok (m : IntMode) (k : Nat) (rest : Program) (n : Nat) (out : List String) :
    denoteTop (k + 1) [] (OptionalPrice.program.take 2 ++ rest) { mode := m, fuel := n } { env := [], out } =
      denoteTop (k + 1) methods rest { mode := m, fuel := n } (ready m out) := by
  have h : (fun k rest n out => denoteTop (k + 1) [] (OptionalPrice.program.take 2 ++ rest) { mode := .cruby, fuel := n } { env := [], out }) =
      fun k rest n out => denoteTop (k + 1) methods rest { mode := .cruby, fuel := n } (ready .cruby out) := by kernel_rfl
  have h' : (fun k rest n out => denoteTop (k + 1) [] (OptionalPrice.program.take 2 ++ rest) { mode := .spinel, fuel := n } { env := [], out }) =
      fun k rest n out => denoteTop (k + 1) methods rest { mode := .spinel, fuel := n } (ready .spinel out) := by kernel_rfl
  cases m
  · exact congrFun (congrFun (congrFun (congrFun h k) rest) n) out
  · exact congrFun (congrFun (congrFun (congrFun h' k) rest) n) out

/-- メソッド `price_or_zero` を呼び、例外なく返した値と、それまでの出力。 -/
def result (m : IntMode) (d n : Nat) (out : List String) (item : Value) : Option (Value × List String) :=
  match table methods (d + 9) "price_or_zero" [item] { mode := m, fuel := n + 9 } (ready m out) with
  | (.ok v, st) => some (v, st.out)
  | _ => none

/-- **`Book.new(price)` の値段は、どんな値でも price になる。** -/
theorem book_price (m : IntMode) (d n : Nat) (out : List String) (price : Value) :
    result m d n out (.obj "Book" [("@price", price)]) = some (price, out) := by
  have h : (fun d n out price => result .cruby d n out (.obj "Book" [("@price", price)])) = fun _ _ out price => some (price, out) := by kernel_rfl
  have h' : (fun d n out price => result .spinel d n out (.obj "Book" [("@price", price)])) = fun _ _ out price => some (price, out) := by kernel_rfl
  cases m
  · exact congrFun (congrFun (congrFun (congrFun h d) n) out) price
  · exact congrFun (congrFun (congrFun (congrFun h' d) n) out) price

/-- **どんな Integer も 0 になる。** `price` がないので NoMethodError が起き、`rescue` の節が受ける。 -/
theorem int_zero (m : IntMode) (d n : Nat) (out : List String) (i : Int) :
    result m d n out (.int i) = some (.int 0, out) := by
  have h : (fun d n out i => result .cruby d n out (.int i)) = fun _ _ out i => some (.int 0, out) := by kernel_rfl
  have h' : (fun d n out i => result .spinel d n out (.int i)) = fun _ _ out i => some (.int 0, out) := by kernel_rfl
  cases m
  · exact congrFun (congrFun (congrFun (congrFun h d) n) out) i
  · exact congrFun (congrFun (congrFun (congrFun h' d) n) out) i

/-- **どんな String も 0 になる。** `price` がないので NoMethodError が起き、`rescue` の節が受ける。 -/
theorem str_zero (m : IntMode) (d n : Nat) (out : List String) (s : String) :
    result m d n out (.str s) = some (.int 0, out) := by
  have h : (fun d n out s => result .cruby d n out (.str s)) = fun _ _ out _ => some (.int 0, out) := by kernel_rfl
  have h' : (fun d n out s => result .spinel d n out (.str s)) = fun _ _ out _ => some (.int 0, out) := by kernel_rfl
  cases m
  · exact congrFun (congrFun (congrFun (congrFun h d) n) out) s
  · exact congrFun (congrFun (congrFun (congrFun h' d) n) out) s

/-- **どんな Float も 0 になる。** `price` がないので NoMethodError が起き、`rescue` の節が受ける。 -/
theorem float_zero (m : IntMode) (d n : Nat) (out : List String) (x : Float.Model) :
    result m d n out (.float x) = some (.int 0, out) := by
  have h : (fun d n out x => result .cruby d n out (.float x)) = fun _ _ out _ => some (.int 0, out) := by kernel_rfl
  have h' : (fun d n out x => result .spinel d n out (.float x)) = fun _ _ out _ => some (.int 0, out) := by kernel_rfl
  cases m
  · exact congrFun (congrFun (congrFun (congrFun h d) n) out) x
  · exact congrFun (congrFun (congrFun (congrFun h' d) n) out) x

/-- **true も false も 0 になる。** `price` がないので NoMethodError が起き、`rescue` の節が受ける。 -/
theorem bool_zero (m : IntMode) (d n : Nat) (out : List String) (b : Bool) :
    result m d n out (.bool b) = some (.int 0, out) := by
  have t_cruby : (fun d n out => result .cruby d n out (.bool true)) = fun _ _ out => some (.int 0, out) := by kernel_rfl
  have t_spinel : (fun d n out => result .spinel d n out (.bool true)) = fun _ _ out => some (.int 0, out) := by kernel_rfl
  have f_cruby : (fun d n out => result .cruby d n out (.bool false)) = fun _ _ out => some (.int 0, out) := by kernel_rfl
  have f_spinel : (fun d n out => result .spinel d n out (.bool false)) = fun _ _ out => some (.int 0, out) := by kernel_rfl
  cases m <;> cases b
  · exact congrFun (congrFun (congrFun f_cruby d) n) out
  · exact congrFun (congrFun (congrFun t_cruby d) n) out
  · exact congrFun (congrFun (congrFun f_spinel d) n) out
  · exact congrFun (congrFun (congrFun t_spinel d) n) out

/-- **nil も 0 になる。** -/
theorem nil_zero (m : IntMode) (d n : Nat) (out : List String) :
    result m d n out .nil = some (.int 0, out) := by
  have h : (fun d n out => result .cruby d n out .nil) = fun _ _ out => some (.int 0, out) := by kernel_rfl
  have h' : (fun d n out => result .spinel d n out .nil) = fun _ _ out => some (.int 0, out) := by kernel_rfl
  cases m
  · exact congrFun (congrFun (congrFun h d) n) out
  · exact congrFun (congrFun (congrFun h' d) n) out

end SpinelSem.Specs.OptionalPrice
