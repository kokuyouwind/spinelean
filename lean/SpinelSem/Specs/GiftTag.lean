import SpinelSem.SpecSupport
import SpinelSem.FromRuby.GiftTag
import SpinelSem.KernelRfl

/-!
# tests/programs/gift_tag.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`GiftTag.Code.<メソッド名>`）と、
それが評価器と一致すること（`GiftTag.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/GiftTag.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.GiftTag

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/gift_tag.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel GiftTag.program =
      { stdout := "[[300, \"gift\"], true]\n[[120, \"none\"], false]\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### 代入し直す `&tag` と `block_given?`

`mark` は、ブロックがなければ `tag` に既定の Proc を入れる。`block_given?` は、代入の後も、渡されたブロックがあるかどうかを答える。
意味論では `&b` を受け取るメソッドの `block_given?` を読めないので、読む前の書き換え（docs/decisions/2026-12-27-block-forms.md）が、
渡されたブロックをはじめに別の変数へ移す形に直した。その形について、どんな Integer の `price` でも次が成り立つことを示す。

- `gift_given`: ブロックを渡せば、値札はそのブロックが付け、`block_given?` は真
- `plain_default`: 省けば、値札は既定の Proc が付け、`tag` に Proc を入れた後でも `block_given?` は偽

前提: このファイルのトップレベルを `plain` の定義まで動かした状態（`ready`）から呼ぶ。呼び出しの深さとくり返しの上限は 9 以上。
-/

/-- メソッド表。 -/
abbrev methods : Methods := [GiftTag.«plain», GiftTag.«gift», GiftTag.«mark»]

/-- `plain` の定義まで動かした後の状態。それまでの出力は `out`。 -/
def ready (m : IntMode) (out : List String) : St :=
  (denoteTop 1 [] (GiftTag.program.take 3) { mode := m, fuel := 1 } { env := [], out }).2

/-- `ready` は、トップレベルが `plain` の定義まで例外なく動いた状態で、そのときのメソッド表は `methods`。 -/
theorem ready_ok (m : IntMode) (k : Nat) (rest : Program) (n : Nat) (out : List String) :
    denoteTop (k + 1) [] (GiftTag.program.take 3 ++ rest) { mode := m, fuel := n } { env := [], out } =
      denoteTop (k + 1) methods rest { mode := m, fuel := n } (ready m out) := by
  cases m <;> rfl

/-- メソッド f を、値 v を渡して呼んだ結果。 -/
def run (m : IntMode) (d n : Nat) (out : List String) (f : String) (v : Value) : Outcome Value :=
  table methods (d + 9) f [v] { mode := m, fuel := n + 9 } (ready m out)

/-- 結果: `[[値, 値札], block_given?]` の、内側の配列の中身と真偽。 -/
def answer : Outcome Value → Option (List Value × Value)
  | (.ok (.ref "Array" i), st) =>
    match arrGet st.heap i with
    | some [.ref "Array" j, given] => (arrGet st.heap j).map (·, given)
    | _ => none
  | _ => none

/-- **`gift(v)` は `[[v, "gift"], true]` を返す。** -/
theorem gift_given (m : IntMode) (d n : Nat) (out : List String) (v : Int) :
    answer (run m d n out "gift" (.int v)) = some ([.int v, .str "gift"], .bool true) := by
  have h : (fun d n out v => answer (run .cruby d n out "gift" (.int v))) =
      fun _ _ _ v => some ([.int v, .str "gift"], .bool true) := by kernel_rfl
  have h' : (fun d n out v => answer (run .spinel d n out "gift" (.int v))) =
      fun _ _ _ v => some ([.int v, .str "gift"], .bool true) := by kernel_rfl
  cases m
  · exact congrFun (congrFun (congrFun (congrFun h d) n) out) v
  · exact congrFun (congrFun (congrFun (congrFun h' d) n) out) v

/-- **`plain(v)` は `[[v, "none"], false]` を返す。** -/
theorem plain_default (m : IntMode) (d n : Nat) (out : List String) (v : Int) :
    answer (run m d n out "plain" (.int v)) = some ([.int v, .str "none"], .bool false) := by
  have h : (fun d n out v => answer (run .cruby d n out "plain" (.int v))) =
      fun _ _ _ v => some ([.int v, .str "none"], .bool false) := by kernel_rfl
  have h' : (fun d n out v => answer (run .spinel d n out "plain" (.int v))) =
      fun _ _ _ v => some ([.int v, .str "none"], .bool false) := by kernel_rfl
  cases m
  · exact congrFun (congrFun (congrFun (congrFun h d) n) out) v
  · exact congrFun (congrFun (congrFun (congrFun h' d) n) out) v

end SpinelSem.Specs.GiftTag
