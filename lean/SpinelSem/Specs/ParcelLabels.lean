import SpinelSem.SpecSupport
import SpinelSem.FromRuby.ParcelLabels
import SpinelSem.KernelRfl

/-!
# tests/programs/parcel_labels.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`ParcelLabels.Code.<メソッド名>`）と、
それが評価器と一致すること（`ParcelLabels.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/ParcelLabels.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.ParcelLabels

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/parcel_labels.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel ParcelLabels.program =
      { stdout := ":air\n\"Osaka\"\n\"books\"\n3\n4\n<books\n[books\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### 組み込みと同じ名前のメソッドと、ブロックの引数に分かれる値

`Label` は、どのオブジェクトにもある `class` と `send` を自分で定義している。`Crate` は `to_ary` を持つので、ブロックの引数が2つなら分かれて渡る。
読む前の書き換え（docs/decisions/2026-12-25-own-names.md）の後の形について、次が成り立つことを示す。

- `kind_of_own_class`: `Label#class` は、クラスではなく、自分で定義したメソッドの値を返す
- `recipient_own_send`・`carried_own_send`: `Label#send` は、自分で定義したメソッドを呼ぶ。引数をメソッドの名前とは見ない
- `first_count_spread`・`last_count_spread`: `map { |_name, count| count }` は、`to_ary` の2つ目の値を集める

前提: このファイルのトップレベルをメソッドの定義まで動かした状態（`ready`）から呼ぶ。呼び出しの深さとくり返しの上限は 29 以上。
-/

/-- トップレベルの文のうち、メソッドの定義まで。 -/
abbrev defs : Program := ParcelLabels.program.dropLast.dropLast

/-- メソッド表。 -/
abbrev methods : Methods :=
  [ParcelLabels.«last_count», ParcelLabels.«first_count», ParcelLabels.«counts», ParcelLabels.«carried», ParcelLabels.«recipient», ParcelLabels.«kind_of»] ++
    ParcelLabels.«Crate».methodsIn [] ++
    [ParcelLabels.«__sr_show», ParcelLabels.«__sr_to_s1», ParcelLabels.«__sr_text»] ++ ParcelLabels.«Label».methodsIn [] ++
    [ParcelLabels.«__sr_ary_one», ParcelLabels.«__sr_ary_level», ParcelLabels.«__sr_ary_deep», ParcelLabels.«__sr_ary_need»,
      ParcelLabels.«__sr_ary_try»]

/-- メソッドの定義まで動かした後の状態。それまでの出力は `out`。 -/
def ready (m : IntMode) (out : List String) : St :=
  (denoteTop 1 [] defs { mode := m, fuel := 1 } { env := [], out }).2

/-- `ready` は、トップレベルがメソッドの定義まで例外なく動いた状態で、そのときのメソッド表は `methods`。 -/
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

/-- メソッド f を呼び、例外なく返した値と、それまでの出力。 -/
def result (m : IntMode) (d n : Nat) (out : List String) (f : String) (args : List Value) : Option (Value × List String) :=
  match table methods (d + 29) f args { mode := m, fuel := n + 29 } (ready m out) with
  | (.ok v, st) => some (v, st.out)
  | _ => none

/-- **`Label.new(kind, text).class` は `kind` を返す。** 組み込みの `class` のように `Label` を返すのではない。 -/
theorem kind_of_own_class (m : IntMode) (d n : Nat) (out : List String) (kind text : Value) :
    result m d n out "kind_of" [kind, text] = some (kind, out) := by
  have h : (fun d n out kind text => result .cruby d n out "kind_of" [kind, text]) =
      fun _ _ out kind _ => some (kind, out) := by kernel_rfl
  have h' : (fun d n out kind text => result .spinel d n out "kind_of" [kind, text]) =
      fun _ _ out kind _ => some (kind, out) := by kernel_rfl
  cases m
  · exact congrFun (congrFun (congrFun (congrFun (congrFun h d) n) out) kind) text
  · exact congrFun (congrFun (congrFun (congrFun (congrFun h' d) n) out) kind) text

/-- **`label.send(to)[:to]` は `to` を返す。** `to` の名前のメソッドを呼ぶのではない。 -/
theorem recipient_own_send (m : IntMode) (d n : Nat) (out : List String) (text to : Value) :
    result m d n out "recipient" [text, to] = some (to, out) := by
  have h : (fun d n out text to => result .cruby d n out "recipient" [text, to]) =
      fun _ _ out _ to => some (to, out) := by kernel_rfl
  have h' : (fun d n out text to => result .spinel d n out "recipient" [text, to]) =
      fun _ _ out _ to => some (to, out) := by kernel_rfl
  cases m
  · exact congrFun (congrFun (congrFun (congrFun (congrFun h d) n) out) text) to
  · exact congrFun (congrFun (congrFun (congrFun (congrFun h' d) n) out) text) to

/-- **`label.send(to)[:text]` は、ラベルの文面を返す。** -/
theorem carried_own_send (m : IntMode) (d n : Nat) (out : List String) (text to : Value) :
    result m d n out "carried" [text, to] = some (text, out) := by
  have h : (fun d n out text to => result .cruby d n out "carried" [text, to]) =
      fun _ _ out text _ => some (text, out) := by kernel_rfl
  have h' : (fun d n out text to => result .spinel d n out "carried" [text, to]) =
      fun _ _ out text _ => some (text, out) := by kernel_rfl
  cases m
  · exact congrFun (congrFun (congrFun (congrFun (congrFun h d) n) out) text) to
  · exact congrFun (congrFun (congrFun (congrFun (congrFun h' d) n) out) text) to

/-- **`Crate` を並べた配列の `map { |_name, count| count }` の1つ目は、1つ目の `Crate` の個数。** -/
theorem first_count_spread (m : IntMode) (d n : Nat) (out : List String) (a b : Value) :
    result m d n out "first_count" [a, b] = some (a, out) := by
  have h : (fun d n out a b => result .cruby d n out "first_count" [a, b]) =
      fun _ _ out a _ => some (a, out) := by kernel_rfl
  have h' : (fun d n out a b => result .spinel d n out "first_count" [a, b]) =
      fun _ _ out a _ => some (a, out) := by kernel_rfl
  cases m
  · exact congrFun (congrFun (congrFun (congrFun (congrFun h d) n) out) a) b
  · exact congrFun (congrFun (congrFun (congrFun (congrFun h' d) n) out) a) b

/-- **最後は、最後の `Crate` の個数。** -/
theorem last_count_spread (m : IntMode) (d n : Nat) (out : List String) (a b : Value) :
    result m d n out "last_count" [a, b] = some (b, out) := by
  have h : (fun d n out a b => result .cruby d n out "last_count" [a, b]) =
      fun _ _ out _ b => some (b, out) := by kernel_rfl
  have h' : (fun d n out a b => result .spinel d n out "last_count" [a, b]) =
      fun _ _ out _ b => some (b, out) := by kernel_rfl
  cases m
  · exact congrFun (congrFun (congrFun (congrFun (congrFun h d) n) out) a) b
  · exact congrFun (congrFun (congrFun (congrFun (congrFun h' d) n) out) a) b

end SpinelSem.Specs.ParcelLabels
