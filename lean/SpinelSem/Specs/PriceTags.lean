import SpinelSem.SpecSupport
import SpinelSem.FromRuby.PriceTags
import SpinelSem.KernelRfl

/-!
# tests/programs/price_tags.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`PriceTags.Code.<メソッド名>`）と、
それが評価器と一致すること（`PriceTags.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/PriceTags.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.PriceTags

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/price_tags.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel PriceTags.program =
      { stdout := "150\n120\n[200, :yen]\n[:blank]\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### merge のブロックと、値にしたクラスの new

読む前の書き換え（docs/decisions/2026-12-24-builtin-blocks.md）は、ブロックつきの `merge` を、キーを順に調べる `__sr_merge` に、
`kind.new(price) { … }` を、`kind` がどのクラスかで分ける式に直す。その形について、どんな値でも（`tagged_tag` はどんな Integer でも）次が成り立つことを示す。

- `latest_new`: 両方の表にある `:tea` の値は、ブロックが返した新しい値になる
- `untouched_old`: 新しい表にない `:tea` の値はもとのままで、例外を起こすブロックは1度も動かない
- `tagged_tag`: `Tag` を渡すと、initialize の `yield` がブロックを1度動かし、`[price, :yen]` を持つ札になる
- `tagged_blank`: `Blank` を渡すと、ブロックは動かず `[:blank]` を持つ札になる

前提: このファイルのトップレベルをメソッドの定義まで動かした状態（`ready`）から呼ぶ。呼び出しの深さとくり返しの上限は 9 以上。
-/

/-- メソッド表。 -/
abbrev methods : Methods :=
  [PriceTags.«tagged», PriceTags.«untouched», PriceTags.«latest»] ++ PriceTags.«Blank».methodsIn [] ++ PriceTags.«Tag».methodsIn [] ++
    [PriceTags.«__sr_merge», PriceTags.«__sr_merge_all»]

/-- メソッドの定義まで動かした後の状態。それまでの出力は `out`。 -/
def ready (m : IntMode) (out : List String) : St :=
  (denoteTop 1 [] (PriceTags.program.take 7) { mode := m, fuel := 1 } { env := [], out }).2

/-- `ready` は、トップレベルがメソッドの定義まで例外なく動いた状態で、そのときのメソッド表は `methods`。 -/
theorem ready_ok (m : IntMode) (k : Nat) (rest : Program) (n : Nat) (out : List String) :
    denoteTop (k + 1) [] (PriceTags.program.take 7 ++ rest) { mode := m, fuel := n } { env := [], out } =
      denoteTop (k + 1) methods rest { mode := m, fuel := n } (ready m out) := by
  have h : (fun k rest n out => denoteTop (k + 1) [] (PriceTags.program.take 7 ++ rest) { mode := .cruby, fuel := n } { env := [], out }) =
      fun k rest n out => denoteTop (k + 1) methods rest { mode := .cruby, fuel := n } (ready .cruby out) := by kernel_rfl
  have h' : (fun k rest n out => denoteTop (k + 1) [] (PriceTags.program.take 7 ++ rest) { mode := .spinel, fuel := n } { env := [], out }) =
      fun k rest n out => denoteTop (k + 1) methods rest { mode := .spinel, fuel := n } (ready .spinel out) := by kernel_rfl
  cases m
  · exact congrFun (congrFun (congrFun (congrFun h k) rest) n) out
  · exact congrFun (congrFun (congrFun (congrFun h' k) rest) n) out

/-- メソッド f を呼んだ結果。 -/
def run (m : IntMode) (d n : Nat) (out : List String) (f : String) (args : List Value) : Outcome Value :=
  table methods (d + 9) f args { mode := m, fuel := n + 9 } (ready m out)

/-- 例外なく返した値と、それまでの出力。 -/
def value : Outcome Value → Option (Value × List String)
  | (.ok v, st) => some (v, st.out)
  | _ => none

/-- 例外なく返した配列の中身と、それまでの出力。 -/
def elements : Outcome Value → Option (List Value × List String)
  | (.ok (.ref "Array" i), st) => (arrGet st.heap i).map (·, st.out)
  | _ => none

/-- **`latest(old, new)` は、どんな値でも new を返す。** -/
theorem latest_new (m : IntMode) (d n : Nat) (out : List String) (old new : Value) :
    value (run m d n out "latest" [old, new]) = some (new, out) := by
  have h : (fun d n out old new => value (run .cruby d n out "latest" [old, new])) = fun _ _ out _ new => some (new, out) := by kernel_rfl
  have h' : (fun d n out old new => value (run .spinel d n out "latest" [old, new])) = fun _ _ out _ new => some (new, out) := by kernel_rfl
  cases m
  · exact congrFun (congrFun (congrFun (congrFun (congrFun h d) n) out) old) new
  · exact congrFun (congrFun (congrFun (congrFun (congrFun h' d) n) out) old) new

/-- **`untouched(old, new)` は、どんな値でも old を返す。** 例外を起こすブロックは動かない。 -/
theorem untouched_old (m : IntMode) (d n : Nat) (out : List String) (old new : Value) :
    value (run m d n out "untouched" [old, new]) = some (old, out) := by
  have h : (fun d n out old new => value (run .cruby d n out "untouched" [old, new])) = fun _ _ out old _ => some (old, out) := by kernel_rfl
  have h' : (fun d n out old new => value (run .spinel d n out "untouched" [old, new])) = fun _ _ out old _ => some (old, out) := by kernel_rfl
  cases m
  · exact congrFun (congrFun (congrFun (congrFun (congrFun h d) n) out) old) new
  · exact congrFun (congrFun (congrFun (congrFun (congrFun h' d) n) out) old) new

/-- **`tagged(Tag, price)` は、どんな Integer でも `[price, :yen]` を返す。** -/
theorem tagged_tag (m : IntMode) (d n : Nat) (out : List String) (price : Int) :
    elements (run m d n out "tagged" [classVal "Tag", .int price]) = some ([.int price, .sym "yen"], out) := by
  have h : (fun d n out price => elements (run .cruby d n out "tagged" [classVal "Tag", .int price])) =
      fun _ _ out price => some ([.int price, .sym "yen"], out) := by kernel_rfl
  have h' : (fun d n out price => elements (run .spinel d n out "tagged" [classVal "Tag", .int price])) =
      fun _ _ out price => some ([.int price, .sym "yen"], out) := by kernel_rfl
  cases m
  · exact congrFun (congrFun (congrFun (congrFun h d) n) out) price
  · exact congrFun (congrFun (congrFun (congrFun h' d) n) out) price

/-- **`tagged(Blank, price)` は、ブロックを動かさずに `[:blank]` を返す。** -/
theorem tagged_blank (m : IntMode) (d n : Nat) (out : List String) (price : Value) :
    elements (run m d n out "tagged" [classVal "Blank", price]) = some ([.sym "blank"], out) := by
  have h : (fun d n out price => elements (run .cruby d n out "tagged" [classVal "Blank", price])) =
      fun _ _ out _ => some ([.sym "blank"], out) := by kernel_rfl
  have h' : (fun d n out price => elements (run .spinel d n out "tagged" [classVal "Blank", price])) =
      fun _ _ out _ => some ([.sym "blank"], out) := by kernel_rfl
  cases m
  · exact congrFun (congrFun (congrFun (congrFun h d) n) out) price
  · exact congrFun (congrFun (congrFun (congrFun h' d) n) out) price

end SpinelSem.Specs.PriceTags
