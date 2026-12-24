import SpinelSem.SpecSupport
import SpinelSem.FromRuby.SpanWidth
import SpinelSem.HeapLemmas

/-!
# tests/programs/span_width.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`SpanWidth.Code.<メソッド名>`）と、
それが評価器と一致すること（`SpanWidth.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/SpanWidth.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.SpanWidth

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/span_width.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel SpanWidth.program =
      { stdout := "3\n8\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-- このファイルの `Span` の `initialize` と `distance` がメソッド表にある。 -/
structure SpanClass (ms : Methods) : Prop where
  init : ms.find? "Span#initialize" =
    some (MethodDef.allocFirst "Span" (ClassMember.toMethod "Span" (.defn SpanWidth.Span.«initialize»)))
  distance : ms.find? "Span#distance" = some (ClassMember.toMethod "Span" (.defn SpanWidth.Span.«distance»))

/-- ファイルの `class Span` を定義したメソッド表は `SpanClass` を満たす。 -/
theorem spanClass_program : SpanClass (SpanWidth.«Span».methodsIn []) := by
  constructor <;> rfl

/-- `a` と `b` の間の長さ。 -/
def width (a b : Int) : Int := if b < a then a - b else b - a

/-- 長さは `b - a` の絶対値。 -/
theorem width_eq (a b : Int) : width a b = ((b - a).natAbs : Int) := by
  unfold width; split <;> omega

/-- 作りかけの `Span`（`@low` と `@high` だけを代入した所）の `distance` は、2つの端の間の長さ。 -/
theorem distance_partial {ms : Methods} (hS : SpanClass ms) {st : St} {o : Nat} {a b : Int}
    (ho : st.heap[o]? = some (.fields [("@high", .int b), ("@low", .int a)])) (k : Nat) (c : Ctx)
    (hr : c.mode = .cruby ∨ int64Ok (width a b) = true) :
    dispatch (table ms (k + 1)) (.ref "Span" o) "distance" [] c st = (.ok (.int (width a b)), st) := by
  have hi : ∀ x v, Env.lookup [("@high", Value.int b), ("@low", Value.int a)] x = v →
      ivar x c { st with env := [(selfKey, .ref "Span" o)] } = (.ok v, { st with env := [(selfKey, .ref "Span" o)] }) := by
    intro x v hv
    simp [ivar, ivarO_ref (st := { st with env := [(selfKey, .ref "Span" o)] }) rfl (show _ = some [("@high", .int b), ("@low", .int a)] by simp [fieldsGet, ho]), hv]
  have hlow := hi "@low" (.int a) rfl
  have hhigh := hi "@high" (.int b) rfl
  rw [dispatch_ref _ _ (by simp) (by simp) (by simp)]
  refine (table_call (st2 := { st with env := [(selfKey, .ref "Span" o)] }) hS.distance rfl ?_).trans rfl
  show denote (table ms k) SpanWidth.Span.«distance».body c { st with env := [(selfKey, .ref "Span" o)] } = _
  rw [SpanWidth.Code.Span.«distance_eq»]
  have hsub : ∀ x y : Int, (c.mode = .cruby ∨ int64Ok (x - y) = true) →
      evalBinOp c.mode .sub (.int x) (.int y) = .ok (.int (x - y)) := by
    intro x y h
    rcases h with h | h
    · simp [h, evalBinOp, intBinOp]
    · simp only [evalBinOp, intBinOp, IntMode.checkArgs, IntMode.check, h, ite_true, ite_self]
  by_cases hlt : b < a <;> simp only [width, hlt, ite_true, ite_false] at hr ⊢ <;>
    simp [SpanWidth.Code.Span.«distance», rubym, hlow, hhigh, hlt, binop, binopO, hsub _ _ hr, liftE]

/-- **`Span.new(a, b)`**: `initialize` が作りかけの自分の `distance` を呼び、`@width` に2つの端の間の長さ（`|b - a|`）を持つ
オブジェクトをヒープの末尾に置く。Spinel モードでは、その長さが 64 ビットに収まるときの話。 -/
theorem span_new {ms : Methods} (hS : SpanClass ms) (a b : Int) (k : Nat) (c : Ctx) (st : St)
    (hr : c.mode = .cruby ∨ int64Ok (width a b) = true) :
    newObj (table ms (k + 2)) "Span" [.int a, .int b] c st =
      (.ok (.ref "Span" st.heap.length),
        { st with heap := st.heap ++ [.fields [("@width", .int ((b - a).natAbs : Int)), ("@high", .int b), ("@low", .int a)]] }) := by
  unfold newObj
  refine (table_call (st2 := St.mk [(ctorKey, .ref "Span" st.heap.length), ("low", .int a), ("high", .int b)] st.out
    (st.heap ++ [.fields [("@width", .int (width a b)), ("@high", .int b), ("@low", .int a)]]) st.frames) hS.init rfl ?_).trans
    (by rw [width_eq])
  have hd := distance_partial hS (st := St.mk [(ctorKey, .ref "Span" st.heap.length), ("low", .int a), ("high", .int b)] st.out
    (st.heap ++ [.fields [("@high", .int b), ("@low", .int a)]]) st.frames) (o := st.heap.length) (by simp) k c hr
  have ha : dispatch (table ms (k + 1)) (.obj "Span" []) "%alloc" [] c
      { st with env := [(ctorKey, .obj "Span" []), ("low", .int a), ("high", .int b)] } =
      (.ok (.ref "Span" st.heap.length), { st with
        env := [(ctorKey, .obj "Span" []), ("low", .int a), ("high", .int b)], heap := st.heap ++ [.fields []] }) := by
    simp [dispatch, dispatchO, allocName, allocO]
  simp only [ctorKey] at hd ha
  simp [MethodDef.allocFirst, ClassMember.toMethod, SpanWidth.Span.«initialize», ctorName, methodKey, denote, rubym,
    ctorKey, selfKey, denoteArgs_nil, allocName, ha, hd, Env.set, Env.put, Env.lookup, List.lookup, var, ivarSet, ivarSetO, curRef,
    fieldsGet, St.setHeap, Env.ivarUpd, selfVal, evalSelf, liftE]

end SpinelSem.Specs.SpanWidth
