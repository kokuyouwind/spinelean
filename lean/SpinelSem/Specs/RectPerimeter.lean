import SpinelSem.SpecSupport
import SpinelSem.FromRuby.RectPerimeter
import SpinelSem.ClassValueLemmas
import SpinelSem.HashEachRaiseLemmas
import SpinelSem.RestLemmas

/-!
# tests/programs/rect_perimeter.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`RectPerimeter.Code.<メソッド名>`）と、
それが評価器と一致すること（`RectPerimeter.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/RectPerimeter.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.RectPerimeter

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/rect_perimeter.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel RectPerimeter.program =
      { stdout := "12\n14\ntrue\nfalse\nundefined method 'volume' for an instance of Rect\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### method_missing が答えるメソッド

書いていない名前の呼び出しは、読む前の書き換え（`harness/source_rewrite_missing.rb`、docs/decisions/2026-12-24-method-table.md）で、
`method_missing` の本体の `name` をその名前にした def の呼び出しになる。`respond_to?(:f)` は `__sr_answers_f` に尋ねる。

- `perimeter_call`: `perimeter` は、辺の長さの和の 2 倍を返す
- `volume_call`: `method_missing` が `super` に渡す名前は、NoMethodError になる
- `answers_perimeter`・`answers_volume`: `respond_to?` の答えは、`method_missing` が答える名前とちょうど同じ
- `perimeter_area`: 答えの間に成り立つ式 `perimeter² = 16 * area + 4 * (幅 - 高さ)²`

前提: Spinel モードでは、計算の途中の値が int64 に収まる。
-/

/-- 幅 `w`・高さ `h` の長方形。 -/
abbrev rect (w h : Int) : Value := .obj "Rect" [("@width", .int w), ("@height", .int h)]
/-- `class Rect` の後のメソッド表。 -/
abbrev methods : Methods := RectPerimeter.«Rect».methodsIn []

/-- 引数の残り `args` を配列にして置いた状態。`*args` を持つメソッドを呼ぶと、この配列が増える。 -/
abbrev withRest (st : St) (args : List Value) : St := { st with heap := st.heap ++ [.arr args] }

/-- メソッドの本体の中の `@width`・`@height`。 -/
theorem ivar_rect (w h : Int) (x : String) (c : Ctx) (S : St) (hS : curFields S.env = some [("@width", .int w), ("@height", .int h)]) :
    ivar x c S = (.ok (Env.lookup [("@width", .int w), ("@height", .int h)] x), S) :=
  ivarO_of_curFields hS x

/-- **`Rect.new(w, h).perimeter` は `(w + h) * 2`**。余分な引数は捨てる。出力も、前からあるオブジェクトも変えない。 -/
theorem perimeter_call (w h : Int) (args : List Value) (k : Nat) (c : Ctx) (st : St) (hs : Fits c.mode (w + h)) (hp : Fits c.mode ((w + h) * 2)) :
    table methods (k + 1) (methodKey "Rect" "perimeter") (rect w h :: args) c st = (.ok (.int ((w + h) * 2)), withRest st args) := by
  refine table_call_rest (r := "args") (st2 := { withRest st args with env := [(selfKey, rect w h), ("args", .ref "Array" st.heap.length)] })
    (m := ClassMember.toMethod "Rect" (.defn RectPerimeter.Rect.«perimeter»)) (by kernel_rfl) rfl (by show 1 ≤ _; simp) ?_
  show denote (table methods k) RectPerimeter.Rect.«perimeter».body c { withRest st args with env := [(selfKey, rect w h), ("args", .ref "Array" st.heap.length)] } = _
  rw [RectPerimeter.Code.Rect.«perimeter_eq»]
  simp [RectPerimeter.Code.Rect.«perimeter», rubym, symLit, ivar_rect w h, curFields, selfKey, ctorKey, Env.lookup, List.lookup, evalBinOp_add hs, evalBinOp_mul hp]

/-- `Rect` のオブジェクトの `class` は `Rect`。 -/
theorem rect_class (H : Heap) (w h : Int) : valueClass? H (rect w h) = some "Rect" := by
  have hb : builtinClassNames.contains "Rect" = false := by decide +kernel
  have hr : reservedClassNames.contains "Rect" = false := by decide +kernel
  have hp : ("Rect".startsWith "%") = false := by decide +kernel
  cases hs : structMembersH H "Rect" <;> simp_all [valueClass?, valueClass?.plain, userObjClass]

/-- **`Rect.new(w, h).volume` は NoMethodError**。`method_missing` の `super` に行く名前で、メッセージは CRuby と同じ。 -/
theorem volume_call (w h : Int) (args : List Value) (k : Nat) (c : Ctx) (st : St) :
    ∃ st', table methods (k + 1) (methodKey "Rect" "volume") (rect w h :: args) c st =
      (.error (.exc "NoMethodError" "undefined method 'volume' for an instance of Rect"), st') ∧ st'.out = st.out := by
  refine ⟨_, table_call_rest_error (r := "__sr_rest") (st2 := { withRest st args with env := [(selfKey, rect w h), ("__sr_rest", .ref "Array" st.heap.length)] })
    (m := ClassMember.toMethod "Rect" (.defn RectPerimeter.Rect.«volume»)) (by kernel_rfl) rfl (by show 1 ≤ _; simp) ?_, rfl⟩
  show denote (table methods k) RectPerimeter.Rect.«volume».body c { withRest st args with env := [(selfKey, rect w h), ("__sr_rest", .ref "Array" st.heap.length)] } = _
  rw [RectPerimeter.Code.Rect.«volume_eq»]
  have hc := dispatchO_class c.mode (fun g ws s => table methods k g ws c s) { withRest st args with env := [(selfKey, rect w h), ("__sr_rest", .ref "Array" st.heap.length)] }
    (v := rect w h) (c := "Rect") (rect_class _ w h)
  simp [RectPerimeter.Code.Rect.«volume», rubym, selfVal, evalSelf, dispatch, hc, liftE]
  rfl

/-- **`respond_to?(:perimeter)` の答えは true**。 -/
theorem answers_perimeter (w h : Int) (k : Nat) (c : Ctx) (st : St) :
    table methods (k + 1) (methodKey "Rect" "__sr_answers_perimeter") [rect w h] c st = (.ok (.bool true), st) :=
  table_call_pure _ (m := ClassMember.toMethod "Rect" (.defn RectPerimeter.Rect.«__sr_answers_perimeter»)) (by kernel_rfl) rfl rfl rfl

/-- **`respond_to?(:volume)` の答えは false**。`method_missing` が NoMethodError にする名前（`volume_call`）は、答えられないと答える。 -/
theorem answers_volume (w h : Int) (k : Nat) (c : Ctx) (st : St) :
    table methods (k + 1) (methodKey "Rect" "__sr_answers_volume") [rect w h] c st = (.ok (.bool false), st) :=
  table_call_pure _ (m := ClassMember.toMethod "Rect" (.defn RectPerimeter.Rect.«__sr_answers_volume»)) (by kernel_rfl) rfl rfl rfl

/-- `Rect.new(w, h).area` は `w * h`。 -/
theorem area_call (w h : Int) (k : Nat) (c : Ctx) (st : St) (hm : Fits c.mode (w * h)) :
    table methods (k + 1) (methodKey "Rect" "area") [rect w h] c st = (.ok (.int (w * h)), st) := by
  refine table_call_pure { st with env := [(selfKey, rect w h)] } (m := ClassMember.toMethod "Rect" (.defn RectPerimeter.Rect.«area»)) (by kernel_rfl) rfl ?_ rfl
  show denote (table methods k) RectPerimeter.Rect.«area».body c { st with env := [(selfKey, rect w h)] } = _
  rw [RectPerimeter.Code.Rect.«area_eq»]
  simp [RectPerimeter.Code.Rect.«area», rubym, ivar_rect w h, curFields, selfKey, ctorKey, Env.lookup, List.lookup, evalBinOp_mul hm]

/-- **周りの長さと面積の関係**: `method_missing` が答える `perimeter` を p、def で書いた `area` を a とすると、p² = 16a + 4(w - h)²。
とくに p² は 16a 以上で、等しいのは正方形のときだけ。 -/
theorem perimeter_area (w h : Int) (args : List Value) (k : Nat) (c : Ctx) (st : St) (hs : Fits c.mode (w + h)) (hp : Fits c.mode ((w + h) * 2))
    (hm : Fits c.mode (w * h)) :
    ∃ p a : Int, table methods (k + 1) (methodKey "Rect" "perimeter") (rect w h :: args) c st = (.ok (.int p), withRest st args) ∧
      table methods (k + 1) (methodKey "Rect" "area") [rect w h] c st = (.ok (.int a), st) ∧ p * p = 16 * a + 4 * ((w - h) * (w - h)) := by
  refine ⟨_, _, perimeter_call w h args k c st hs hp, area_call w h k c st hm, ?_⟩
  grind

end SpinelSem.Specs.RectPerimeter
