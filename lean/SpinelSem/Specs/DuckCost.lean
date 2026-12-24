import SpinelSem.SpecSupport
import SpinelSem.FromRuby.DuckCost
import SpinelSem.KernelRfl

/-!
# tests/programs/duck_cost.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`DuckCost.Code.<メソッド名>`）と、
それが評価器と一致すること（`DuckCost.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/DuckCost.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.DuckCost

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/duck_cost.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel DuckCost.program =
      { stdout := "120\n0\n0\n0\nfalse\ntrue\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### 尋ねてから呼ぶメソッド

読む前の書き換え（docs/decisions/2026-12-24-respond-to.md）は、`item.respond_to?(:cost)` を、値のクラスごとに名前の一覧で答える
`__sr_responds` の呼び出しに直す。その形について、どんな値段でも次が成り立つことを示す。

- `card_cost_price`: `cost` を持つ `Card` の値段は、作るときに渡した値になる
- `gift_cost_zero`: `cost` を持たない `Gift` は 0 になり、ないメソッドを呼ぶ例外は起きない
- `cost_of_int`: どんな Integer も 0 になる
- `margin_hidden`・`margin_shown`: private の `margin` は、2つめの引数が false なら見えず、true なら見える

前提: このファイルのトップレベルをメソッドの定義まで動かした状態（`ready`）から呼ぶ。呼び出しの深さとくり返しの上限は 9 以上。
-/

/-- メソッド表。 -/
abbrev methods : Methods :=
  [DuckCost.«margin_seen», DuckCost.«gift_cost», DuckCost.«card_cost», DuckCost.«cost_of»] ++ DuckCost.«Gift».methodsIn [] ++
    DuckCost.«Card».methodsIn [] ++
    [DuckCost.«__sr_responds_by_table», DuckCost.«__sr_responds_of_object», DuckCost.«__sr_responds_all», DuckCost.«__sr_responds»,
      DuckCost.«__sr_responds_name»]

/-- メソッドの定義まで動かした後の状態。それまでの出力は `out`。 -/
def ready (m : IntMode) (out : List String) : St :=
  (denoteTop 1 [] (DuckCost.program.take 11) { mode := m, fuel := 1 } { env := [], out }).2

/-- `ready` は、トップレベルがメソッドの定義まで例外なく動いた状態で、そのときのメソッド表は `methods`。 -/
theorem ready_ok (m : IntMode) (k : Nat) (rest : Program) (n : Nat) (out : List String) :
    denoteTop (k + 1) [] (DuckCost.program.take 11 ++ rest) { mode := m, fuel := n } { env := [], out } =
      denoteTop (k + 1) methods rest { mode := m, fuel := n } (ready m out) := by
  have h : (fun k rest n out => denoteTop (k + 1) [] (DuckCost.program.take 11 ++ rest) { mode := .cruby, fuel := n } { env := [], out }) =
      fun k rest n out => denoteTop (k + 1) methods rest { mode := .cruby, fuel := n } (ready .cruby out) := by kernel_rfl
  have h' : (fun k rest n out => denoteTop (k + 1) [] (DuckCost.program.take 11 ++ rest) { mode := .spinel, fuel := n } { env := [], out }) =
      fun k rest n out => denoteTop (k + 1) methods rest { mode := .spinel, fuel := n } (ready .spinel out) := by kernel_rfl
  cases m
  · exact congrFun (congrFun (congrFun (congrFun h k) rest) n) out
  · exact congrFun (congrFun (congrFun (congrFun h' k) rest) n) out

/-- メソッド f を呼び、例外なく返した値と、それまでの出力。 -/
def result (m : IntMode) (d n : Nat) (out : List String) (f : String) (args : List Value) : Option (Value × List String) :=
  match table methods (d + 9) f args { mode := m, fuel := n + 9 } (ready m out) with
  | (.ok v, st) => some (v, st.out)
  | _ => none

/-- **`card_cost(price)` は、どんな値でも price を返す。** -/
theorem card_cost_price (m : IntMode) (d n : Nat) (out : List String) (price : Value) :
    result m d n out "card_cost" [price] = some (price, out) := by
  have h : (fun d n out price => result .cruby d n out "card_cost" [price]) = fun _ _ out price => some (price, out) := by kernel_rfl
  have h' : (fun d n out price => result .spinel d n out "card_cost" [price]) = fun _ _ out price => some (price, out) := by kernel_rfl
  cases m
  · exact congrFun (congrFun (congrFun (congrFun h d) n) out) price
  · exact congrFun (congrFun (congrFun (congrFun h' d) n) out) price

/-- **`gift_cost` は 0 を返す。** `Gift` に `cost` はないが、NoMethodError は起きない。 -/
theorem gift_cost_zero (m : IntMode) (d n : Nat) (out : List String) :
    result m d n out "gift_cost" [] = some (.int 0, out) := by
  have h : (fun d n out => result .cruby d n out "gift_cost" []) = fun _ _ out => some (.int 0, out) := by kernel_rfl
  have h' : (fun d n out => result .spinel d n out "gift_cost" []) = fun _ _ out => some (.int 0, out) := by kernel_rfl
  cases m
  · exact congrFun (congrFun (congrFun h d) n) out
  · exact congrFun (congrFun (congrFun h' d) n) out

/-- **`cost_of(item)` は、どんな Integer でも 0 を返す。** -/
theorem cost_of_int (m : IntMode) (d n : Nat) (out : List String) (item : Int) :
    result m d n out "cost_of" [.int item] = some (.int 0, out) := by
  have h : (fun d n out item => result .cruby d n out "cost_of" [.int item]) = fun _ _ out _ => some (.int 0, out) := by kernel_rfl
  have h' : (fun d n out item => result .spinel d n out "cost_of" [.int item]) = fun _ _ out _ => some (.int 0, out) := by kernel_rfl
  cases m
  · exact congrFun (congrFun (congrFun (congrFun h d) n) out) item
  · exact congrFun (congrFun (congrFun (congrFun h' d) n) out) item

/-- **private の `margin` は、2つめの引数が false なら見えない。** -/
theorem margin_hidden (m : IntMode) (d n : Nat) (out : List String) (price : Value) :
    result m d n out "margin_seen" [price, .bool false] = some (.bool false, out) := by
  have h : (fun d n out price => result .cruby d n out "margin_seen" [price, .bool false]) = fun _ _ out _ => some (.bool false, out) := by kernel_rfl
  have h' : (fun d n out price => result .spinel d n out "margin_seen" [price, .bool false]) = fun _ _ out _ => some (.bool false, out) := by kernel_rfl
  cases m
  · exact congrFun (congrFun (congrFun (congrFun h d) n) out) price
  · exact congrFun (congrFun (congrFun (congrFun h' d) n) out) price

/-- **2つめの引数が true なら、private の `margin` も見える。** -/
theorem margin_shown (m : IntMode) (d n : Nat) (out : List String) (price : Value) :
    result m d n out "margin_seen" [price, .bool true] = some (.bool true, out) := by
  have h : (fun d n out price => result .cruby d n out "margin_seen" [price, .bool true]) = fun _ _ out _ => some (.bool true, out) := by kernel_rfl
  have h' : (fun d n out price => result .spinel d n out "margin_seen" [price, .bool true]) = fun _ _ out _ => some (.bool true, out) := by kernel_rfl
  cases m
  · exact congrFun (congrFun (congrFun (congrFun h d) n) out) price
  · exact congrFun (congrFun (congrFun (congrFun h' d) n) out) price

end SpinelSem.Specs.DuckCost
