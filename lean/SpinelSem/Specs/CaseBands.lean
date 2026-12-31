import SpinelSem.SpecSupport
import SpinelSem.FromRuby.CaseBands
import SpinelSem.KernelRfl
import SpinelSem.ExcLemmas
import SpinelSem.ClassWorldLemmas
import SpinelSem.LogicLemmas

/-!
# tests/programs/case_bands.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`CaseBands.Code.<メソッド名>`）と、
それが評価器と一致すること（`CaseBands.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/CaseBands.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.CaseBands

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/case_bands.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel CaseBands.program =
      { stdout := "-3 cold\n5 cold\n6 mild\n27 mild\n28 hot\n41 mild\ntrue\nfalse\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### 自作の `===` で場合分けする `case`

クラスが定義した `===` は、読む前の書き換え（`harness/source_rewrite_case_eq.rb`、docs/decisions/2026-12-24-array-pack.md）で
`__sr_case_eq` という名前のメソッドになり、`p === v` と `when p` は `__sr_eqq(p, v)` の呼び出しになる。

- `case_eq_call`: `Band.new(low, high) === x` は、`low ≤ x` かつ `x ≤ high` のときちょうど true
- `eqq_call`: `__sr_eqq` は、`Band` のオブジェクトなら、その `===` の答えを返す
- `label_call`: `label(x, cold, hot)` の答え。上の `when` が先に選ばれる
- `label_cold`・`label_hot`・`label_mild`: 答えごとの条件。範囲が重ならなければ、`when` の順は答えに関係しない

前提は、範囲の両端と `x` が Integer であること。大きさの条件はない（比べるだけで、計算をしない）。
-/

/-- `Band.new(low, high)`。 -/
abbrev band (low high : Int) : Value := .obj "Band" [("@low", .int low), ("@high", .int high)]

/-- 全部の定義の後のメソッド表。 -/
def methods : Methods := CaseBands.«label» :: CaseBands.«Band».methodsIn [CaseBands.«__sr_eqq»] ++ [CaseBands.«__sr_eqq»]

/-- `low..high` に x があるか。 -/
def within (low high x : Int) : Bool := decide (low ≤ x) && decide (x ≤ high)

/-- **`Band.new(low, high) === x` は、x が両端を含む範囲にあるとき、ちょうど true**。 -/
theorem case_eq_call (low high x : Int) (k : Nat) (c : Ctx) (st : St) :
    table methods (k + 1) (methodKey "Band" "__sr_case_eq") [band low high, .int x] c st = (.ok (.bool (within low high x)), st) := by
  refine table_call_pure { st with env := [(selfKey, band low high), ("x", .int x)] }
    (m := ClassMember.toMethod "Band" (.defn CaseBands.Band.«__sr_case_eq»)) (by kernel_rfl) rfl ?_ rfl
  show denote (table methods k) CaseBands.Band.«__sr_case_eq».body c { st with env := [(selfKey, band low high), ("x", .int x)] } = _
  rw [CaseBands.Code.Band.«__sr_case_eq_eq»]
  have hi (y : String) : ivar y c { st with env := [("self", band low high), ("x", .int x)] } =
      (.ok (Env.lookup [("@low", .int low), ("@high", .int high)] y), { st with env := [("self", band low high), ("x", .int x)] }) :=
    ivarO_of_curFields (by simp [curFields, selfKey, ctorKey, List.lookup]) y
  by_cases h : low ≤ x <;> (
    show CaseBands.Code.Band.«__sr_case_eq» _ c { st with env := [("self", band low high), ("x", .int x)] } = _
    simp [CaseBands.Code.Band.«__sr_case_eq», rubym, hi, Env.lookup, List.lookup, within, h, selfKey])

/-- `Band` は Struct で作ったクラスではない（`class Band` で定義したので、動かしている間はいつも成り立つ）。 -/
abbrev Plain (st : St) : Prop := structMembersH st.heap "Band" = none

/-- `Band` のオブジェクトは、`===`（書き換えた後の `__sr_case_eq`）を持つと答える。 -/
theorem responds (low high : Int) (k : Nat) (c : Ctx) (st : St) (hst : Plain st) :
    table methods (k + 1) (methodKey "Band" "respond_to?") [band low high, .sym "__sr_case_eq"] c st = (.ok (.bool true), st) := by
  have hk : hashObjKeyOk st.heap "Band" = true := by simp [hashObjKeyOk, hst]; decide
  have hf : (methods.find? (methodKey "Band" "__sr_case_eq")).isSome = true := by kernel_rfl
  have hd : methodKey "Band" "respond_to?" ≠ methodKey "Band" digOn := by simp [methodKey, digOn]
  have hi : objIntrospect methods (methodKey "Band" "respond_to?") [band low high, .sym "__sr_case_eq"] st = some (.inl (.ok (.bool true), st)) := by
    simp only [objIntrospect, Value.className, hd, ite_false, hk, hf]
    rfl
  have h1 : methods.find? (methodKey "Band" "respond_to?") = none := by kernel_rfl
  have h2 : blockTarget? methods (methodKey "Band" "respond_to?") = none := by kernel_rfl
  have h3 : procArgTarget? methods (methodKey "Band" "respond_to?") = none := by kernel_rfl
  have h4 : builtinEnumTarget? (methodKey "Band" "respond_to?") = none := by kernel_rfl
  have h5 : methodKey "Band" "respond_to?" ≠ procCallName := by decide +kernel
  rw [table_succ]
  have h6 : worldHook? methods (methodKey "Band" "respond_to?") [band low high, .sym "__sr_case_eq"] st = none :=
    worldHook?_none (methodKey_ne (by decide)) (methodKey_ne (by decide)) (by decide)
  simp only [invokeO, h1, h2, h3, h4, h5, h6, ↓reduceIte, hi]

/-- **`__sr_eqq(p, x)`（`p === x` と `when p` を書き換えた呼び出し）は、`Band` のオブジェクトなら、その `===` の答え**。 -/
theorem eqq_call (low high x : Int) (k : Nat) (c : Ctx) (st : St) (hst : Plain st) :
    table methods (k + 2) "__sr_eqq" [band low high, .int x] c st = (.ok (.bool (within low high x)), st) := by
  refine table_call_pure { st with env := [("p", band low high), ("v", .int x)] } (m := CaseBands.«__sr_eqq») (by kernel_rfl) rfl ?_ rfl
  show denote (table methods (k + 1)) CaseBands.«__sr_eqq».body c { st with env := [("p", band low high), ("v", .int x)] } = _
  rw [CaseBands.Code.«__sr_eqq_eq»]
  have hs : isAVH st.heap (band low high) "String" = false := rfl
  have hp : isAVH st.heap (band low high) "Proc" = false := rfl
  have hr := responds low high k c { st with env := [("p", band low high), ("v", .int x)] } hst
  have hc := case_eq_call low high x k c { st with env := [("p", band low high), ("v", .int x)] }
  simp only [band] at hr hc
  simp [CaseBands.Code.«__sr_eqq», rubym, isAM_run, Env.lookup, List.lookup, hs, hp, dispatch_obj, symLit, hr, hc]

/-- `case x; when cold …; when hot …; else …; end` の答え。 -/
def answer (inCold inHot : Bool) : String := if inCold then "cold" else if inHot then "hot" else "mild"

/-- **`label(x, cold, hot)` は、`cold` の範囲なら "cold"、そうでなく `hot` の範囲なら "hot"、どちらでもなければ "mild"**。
出力も、前からあるオブジェクトも変えない。 -/
theorem label_call (cl ch hl hh x : Int) (k : Nat) (c : Ctx) (st : St) (hst : Plain st) :
    table methods (k + 3) "label" [.int x, band cl ch, band hl hh] c st = (.ok (.str (answer (within cl ch x) (within hl hh x))), st) := by
  have E := fun (l h : Int) => eqq_call l h x k c { st with env := [("__sr_1", .int x), ("x", .int x), ("cold", band cl ch), ("hot", band hl hh)] } hst
  refine table_call_pure { st with env := Env.set [("x", .int x), ("cold", band cl ch), ("hot", band hl hh)] "__sr_1" (.int x) } (m := CaseBands.«label») (by kernel_rfl) rfl ?_ rfl
  show denote (table methods (k + 2)) CaseBands.«label».body c { st with env := [("x", .int x), ("cold", band cl ch), ("hot", band hl hh)] } = _
  rw [CaseBands.Code.«label_eq»]
  cases h1 : within cl ch x <;> cases h2 : within hl hh x <;>
    simp [CaseBands.Code.«label», rubym, Env.lookup, Env.set, List.lookup, E, h1, h2, answer]

/-- 答えが "cold" になるのは、x が `cold` の範囲にあるときちょうど。 -/
theorem label_cold (cl ch hl hh x : Int) : answer (within cl ch x) (within hl hh x) = "cold" ↔ cl ≤ x ∧ x ≤ ch := by
  by_cases h1 : cl ≤ x <;> by_cases h2 : x ≤ ch <;> by_cases h3 : hl ≤ x <;> by_cases h4 : x ≤ hh <;> simp [answer, within, h1, h2, h3, h4]

/-- 答えが "mild" になるのは、x がどちらの範囲にもないときちょうど。 -/
theorem label_mild (cl ch hl hh x : Int) : answer (within cl ch x) (within hl hh x) = "mild" ↔ ¬(cl ≤ x ∧ x ≤ ch) ∧ ¬(hl ≤ x ∧ x ≤ hh) := by
  by_cases h1 : cl ≤ x <;> by_cases h2 : x ≤ ch <;> by_cases h3 : hl ≤ x <;> by_cases h4 : x ≤ hh <;> simp [answer, within, h1, h2, h3, h4]

/-- **2つの範囲が重ならなければ、答えが "hot" になるのは x が `hot` の範囲にあるときちょうど**。`when` を書く順は答えに関係しない。 -/
theorem label_hot (cl ch hl hh x : Int) (h : ch < hl) : answer (within cl ch x) (within hl hh x) = "hot" ↔ hl ≤ x ∧ x ≤ hh := by
  by_cases h1 : cl ≤ x <;> by_cases h2 : x ≤ ch <;> by_cases h3 : hl ≤ x <;> by_cases h4 : x ≤ hh <;> simp [answer, within, h1, h2, h3, h4] <;> omega

end SpinelSem.Specs.CaseBands
